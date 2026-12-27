# Run after lake build --wfail. Ruby standard library, no network access.
require 'json'
require 'digest'
require 'open3'
Dir.chdir(__dir__)
hashes = ->(path) { Digest::SHA256.file(path).hexdigest }
manifest = 'coverage-manifest.json'
generate = ARGV.delete('--refresh')
paper = ENV.fetch('PAPER_ROOT', '../..')
def expand(path, root)
  File.read(path).gsub(/\\input\{([^}]+)\}/) do
    expand(File.join(root, Regexp.last_match(1) + '.tex'), root)
  end
end
rows = Hash.new { |h, k| h[k] = [] }
['COVERAGE.md', *Dir['ScaleChecks/*.md'].sort].each do |path|
  File.readlines(path).grep(/^\| /).each do |line|
    _, loc, refs = line.split('|')
    names = refs.scan(/[\x60]([A-Z]\w*(?:\.[\w']+)+)[\x60]/).flatten
    loc.scan(/[\x60]([a-z][\w:-]*:[\w:-]+)[\x60]/).flatten.each do |k|
      rows[k] |= names
    end
  end
end
path = File.join(paper, 'scalemeasures.tex')
if File.file?(path)
  source = expand(path, paper)
  body, boundary, = source.partition('\section*{Statements and Declarations}')
  abort 'missing declarations boundary' if boundary.empty?
  body_hash = Digest::SHA256.hexdigest(body)
  formal = /\\begin\{(definition|lemma|theorem|corollary|proposition|example)\}(.*?)\\end\{\1\}/m
  labels = source.scan(formal).map do |kind, body|
    [kind, body[/\\label\{([^}]+)\}/, 1], Digest::SHA256.hexdigest(body)]
  end
  all = source.scan(/\\label\{([^}]+)\}/).flatten
  abort 'duplicate labels' unless all == all.uniq
  eqs = all.grep(/^eq:/)
  abort "stale locators #{rows.keys - all}" unless (rows.keys - all).empty?
  if ENV['PAPER_AUX']
    built = File.read(ENV['PAPER_AUX']).scan(/\\newlabel\{([^}]+)\}/).flatten
    abort "unresolved #{all - built}" unless (all - built).empty?
  end
  puts "Checked active source, #{labels.size} statements and #{eqs.size} equations."
else
  abort 'Missing manuscript' if generate || ENV.key?('PAPER_ROOT')
  data = JSON.parse(File.read(manifest))
  body_hash = data.fetch('article_sha256')
  labels = data.fetch('statements')
  eqs = data.fetch('equations')
  puts 'Standalone check against the released inventory.'
end
expected = labels.map { |r| r[1] } + eqs
missing = expected.select { |k| rows[k].empty? }
abort "missing #{missing.inspect}" unless missing.empty?
current = JSON.pretty_generate({article_sha256: body_hash, statements: labels,
                                equations: eqs, mapping: rows.sort.to_h}) + "\n"
File.write(manifest, current) if generate
abort 'article or coverage map changed' unless File.read(manifest) == current
vendor = JSON.parse(File.read('provenance.json'))
vendor.each do |file, info|
  abort "vendored file #{file} changed" unless hashes.call(file) == info['sha256']
end
files = Dir['ScaleChecks/*.lean'].sort
sources = Dir['*.lean', '*/*.lean'].sort - ['AxiomAudit.lean']
abort 'source inventory mismatch' unless sources == (files + vendor.keys + ['ScaleChecks.lean']).sort
decls = []
theorems = []
sources.each do |file|
  code = File.read(file).gsub(%r{/\-.*?\-/}m, '').gsub(/--[^\n]*/, '')
  abort "untrusted construct in #{file}" if code.match?(/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|run_tac)\b/)
  next unless files.include?(file)
  stack = []
  code.each_line do |line|
    case line
    when /^namespace (\S+)/ then stack << $1
    when /^(?:noncomputable )?section(?:\s|$)/ then stack << nil
    when /^end(?:\s|$)/ then stack.pop
    when /^(?:@\[.*?\]\s+)?(?:noncomputable )?(theorem|lemma|def|structure|abbrev|instance)\s+([a-zA-Z_][\w'.]*)/
      name = (stack.compact + [$2]).join('.')
      decls << name
      theorems << name if %w[lemma theorem].include?($1)
    end
  end
end
names = (decls + rows.values.flatten).uniq.sort
commands = ['import ScaleChecks'] +
  names.map { |n| "#print axioms #{n}" }
out, err, status = Open3.capture3('lake', 'env', 'lean', '--stdin',
                                  stdin_data: commands.join("\n") + "\n")
File.write('axiom-audit.log', out + err)
abort 'Lean failed. See axiom-audit.log' unless status.success?
count = out.scan(/(?:depends on axioms:|does not depend on any axioms)/).size
abort "audit printed #{count} of #{names.size}" unless count == names.size
axioms = out.scan(/depends on axioms:\s*\[([^\]]*)\]/m).flatten
            .flat_map { |a| a.split(',').map(&:strip) }.uniq.sort
abort "unexpected #{axioms}" unless (axioms - %w[Classical.choice propext Quot.sound]).empty?
report = {toolchain: File.read('lean-toolchain').strip, statements: labels.size,
          equations: eqs.size, named_theorems: theorems.uniq.size,
          named_declarations: decls.uniq.size, audited: count, axioms: axioms}
puts JSON.pretty_generate(report)
report[:source_sha256] = (sources + [manifest, 'audit.rb', 'lake-manifest.json',
  'lakefile.toml', 'lean-toolchain']).to_h { |s| [s, hashes.call(s)] }
result = JSON.pretty_generate(report) + "\n"
File.write('checks.json', result) if generate
abort 'source hashes or results differ' unless File.read('checks.json') == result
