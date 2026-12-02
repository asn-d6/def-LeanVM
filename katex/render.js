// Render TeX with KaTeX for make_book.py.
// Input on stdin: a JSON list of [tex, display]. Output on stdout: a JSON list of HTML
// strings. An error in any formula stops the run with exit code 1.
const katex = require("./katex.min.js");

let input = "";
process.stdin.setEncoding("utf8");
process.stdin.on("data", (chunk) => { input += chunk; });
process.stdin.on("end", () => {
  const items = JSON.parse(input);
  const out = [];
  const errors = [];
  for (const [tex, display] of items) {
    try {
      out.push(katex.renderToString(tex, {
        displayMode: display,
        throwOnError: true,
        strict: "ignore",
        output: "htmlAndMathml",
      }));
    } catch (e) {
      errors.push(tex + "\n    " + e.message);
      out.push("");
    }
  }
  if (errors.length) {
    process.stderr.write("KaTeX errors:\n" + errors.join("\n") + "\n");
    process.exit(1);
  }
  process.stdout.write(JSON.stringify(out));
});
