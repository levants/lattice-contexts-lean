# Run from this directory. Standard-library Ruby only.
require 'json'
require 'digest'
require 'open3'

ROOT = File.expand_path(__dir__)
PAPER = File.expand_path(ENV.fetch('PAPER_ROOT', '../..'), ROOT)
LAKE = ENV.fetch('LAKE_BIN', 'lake')
errors = []
manifest = JSON.parse(File.read(File.join(ROOT, 'coverage-manifest.json')))

def expand_tex(path)
  File.read(path).gsub(/\\input\{([^}]+)\}/) do
    expand_tex(File.join(PAPER, Regexp.last_match(1) + '.tex'))
  end
end
labels = JSON.parse(File.read(File.join(ROOT, 'statement-labels.json')))
path = File.join(PAPER, 'bondinfolimits.tex')
if ENV.key?('PAPER_ROOT') || File.file?(path)
  source = expand_tex(path)
  formal = 'theorem|lemma|proposition|corollary|definition|example'
  live = source.scan(/\\begin\{(#{formal})\}(.*?)\\end\{\1\}/m).map do |_, body|
    body[/\\label\{([^}]+)\}/, 1]
  end
  errors << 'Manuscript label sequence changed' unless labels == live
  puts 'Compared with the active manuscript.'
else
  puts 'Standalone audit using the released statement-labels.json.'
end
errors << 'Duplicate statement labels' unless labels.uniq == labels
errors << 'Coverage labels differ from active formal statements' unless
  manifest.map { |e| e.fetch('label') }.sort == labels.sort
allowed_statuses = %w[checked]
manifest.each do |entry|
  errors << 'Empty declaration list' if entry.fetch('declarations').empty?
  errors << "Invalid status: #{entry}" unless allowed_statuses.include?(entry['status'])
end

files = Dir[File.join(ROOT, 'LimitsChecks', '*.lean')].sort
new_declarations = []
declaration = /^(?:noncomputable\s+)?(?:theorem|def|abbrev|structure|instance)
               \s+([\p{L}_][\p{L}\p{M}\p{N}_'.]*)/x
files.each do |path|
  namespace = []
  File.readlines(path).each_with_index do |line, i|
    if line =~ /^namespace (\S+)/
      namespace << Regexp.last_match(1)
    elsif line =~ /^end(?:\s+\S+)?\s*$/
      namespace.pop
    elsif line =~ declaration
      new_declarations << [*namespace, Regexp.last_match(1)].join('.')
    end
    errors << "Lean source width #{path}:#{i + 1}" if line.chomp.size > 100
  end
end
all_sources = files + Dir[File.join(ROOT, 'BondChecks*.lean')] +
  Dir[File.join(ROOT, 'CharacterizationsChecks', '*.lean')]
all_sources.each do |path|
  # Nested block comments are not used in these source files.
  code = File.read(path).gsub(%r{/\-.*?\-/}m, '').gsub(/--[^\n]*/, '')
  if code.match?(/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|run_tac)\b/)
    errors << "Untrusted proof construct in #{path}"
  end
end

provenance = JSON.parse(File.read(File.join(ROOT, 'provenance.json')))
provenance.each do |entry|
  path = File.join(ROOT, entry.fetch('file'))
  errors << "Vendored source hash changed: #{path}" unless
    Digest::SHA256.file(path).hexdigest == entry.fetch('sha256')
end
checks = manifest.flat_map { |e| e.fetch('declarations') }.uniq
audited_declarations = (new_declarations + checks).uniq
commands = ['import LimitsChecks', ''] + checks.map { |d| "#check #{d}" } +
  [''] + audited_declarations.map { |d| "#print axioms #{d}" }
File.write(File.join(ROOT, 'AxiomAudit.lean'), commands.join("\n") + "\n")

Dir.chdir(ROOT) do
  runs = [
    ['formalization-build.log', [LAKE, 'build']],
    ['axiom-audit.log', [LAKE, 'env', 'lean', 'AxiomAudit.lean']],
    ['kernel-replay.log', [LAKE, 'env', 'leanchecker', '--fresh', '--verbose', 'LimitsChecks']]
  ]
  runs.each do |log, command|
    out, err, status = Open3.capture3(*command)
    File.write(log, out + err)
    errors << "Failed #{command.join(' ')}; see #{log}" unless status.success?
  end
end
axiom_log = File.read(File.join(ROOT, 'axiom-audit.log'))
axioms = axiom_log.scan(/depends on axioms:\s*\[([^\]]*)\]/m)
  .flatten.flat_map { |s| s.split(',').map(&:strip) }.uniq.sort
unapproved = axioms - %w[Classical.choice Quot.sound propext]
errors << "Unexpected axioms: #{unapproved}" unless unapproved.empty?
printed = axiom_log.scan(/(?:depends on axioms:|does not depend on any axioms)/).size
errors << 'Incomplete axiom audit' unless printed == audited_declarations.size
hashes = (all_sources + [File.join(ROOT, 'LimitsChecks.lean')]).map do |path|
  [path.sub(ROOT + '/', ''), Digest::SHA256.file(path).hexdigest]
end.to_h
counts = manifest.group_by { |e| e['status'] }.transform_values(&:size)
report = {
  'lean_toolchain' => File.read(File.join(ROOT, 'lean-toolchain')).strip,
  'active_manuscript_statements' => labels.size,
  'coverage_status_counts' => counts,
  'new_named_declarations_audited' => new_declarations.size,
  'total_declarations_audited' => audited_declarations.size,
  'dependency_lock_sha256' => Digest::SHA256.file(File.join(ROOT, 'lake-manifest.json')).hexdigest,
  'axioms' => axioms,
  'source_sha256' => hashes,
  'errors' => errors
}
File.write(File.join(ROOT, 'formalization-checks.json'), JSON.pretty_generate(report) + "\n")
puts JSON.pretty_generate(report.reject { |k, _| k == 'source_sha256' })
abort errors.join("\n") unless errors.empty?
