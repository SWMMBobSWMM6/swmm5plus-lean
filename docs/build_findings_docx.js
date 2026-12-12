// Builds the running findings document from findings.json.
// Usage: node build_findings_docx.js findings.json SWMM5plus-Lean-Findings.docx
const fs = require("fs");
const {
  Document, Packer, Paragraph, TextRun, Table, TableRow, TableCell, WidthType,
  ShadingType, BorderStyle, AlignmentType, LevelFormat, HeadingLevel, Footer, PageNumber,
} = require("docx");

const [, , inPath, outPath] = process.argv;
const d = JSON.parse(fs.readFileSync(inPath, "utf8"));

const FONT = "Arial";
const MONO = "Consolas";
const W = 9360; // content width, US Letter with 1" margins

const p = (text, opts = {}) =>
  new Paragraph({ spacing: { after: 120 }, ...opts, children: [new TextRun({ text, font: FONT, size: 22, ...(opts.run || {}) })] });

const labelled = (label, text) =>
  new Paragraph({
    spacing: { after: 100 },
    children: [
      new TextRun({ text: label + "  ", bold: true, font: FONT, size: 22 }),
      new TextRun({ text, font: FONT, size: 22 }),
    ],
  });

const codeBlock = (code) =>
  code.split("\n").map(
    (line, i, arr) =>
      new Paragraph({
        shading: { type: ShadingType.CLEAR, fill: "F2F2F2", color: "auto" },
        spacing: { before: i === 0 ? 60 : 0, after: i === arr.length - 1 ? 140 : 0 },
        indent: { left: 200 },
        children: [new TextRun({ text: line.length ? line : " ", font: MONO, size: 17 })],
      })
  );

const bullet = (text) =>
  new Paragraph({ numbering: { reference: "bullets", level: 0 }, spacing: { after: 60 },
    children: [new TextRun({ text, font: FONT, size: 22 })] });

const border = { style: BorderStyle.SINGLE, size: 4, color: "BFBFBF" };
const borders = { top: border, bottom: border, left: border, right: border };

function cell(text, width, opts = {}) {
  return new TableCell({
    borders, width: { size: width, type: WidthType.DXA },
    shading: opts.fill ? { type: ShadingType.CLEAR, fill: opts.fill, color: "auto" } : undefined,
    margins: { top: 60, bottom: 60, left: 100, right: 100 },
    children: [new Paragraph({ children: [new TextRun({ text, font: FONT, size: 19, bold: !!opts.bold })] })],
  });
}

function table(cols, header, rows) {
  return new Table({
    width: { size: W, type: WidthType.DXA },
    columnWidths: cols,
    rows: [
      new TableRow({ tableHeader: true, children: header.map((h, i) => cell(h, cols[i], { bold: true, fill: "D9E2F3" })) }),
      ...rows.map((r) => new TableRow({ children: r.map((t, i) => cell(String(t), cols[i])) })),
    ],
  });
}

const sevFill = { High: "F4CCCC", Medium: "FCE5CD", Low: "D9EAD3" };

const children = [];
children.push(new Paragraph({ heading: HeadingLevel.TITLE, children: [new TextRun({ text: d.title, font: FONT })] }));
children.push(p(d.subtitle, { run: { italics: true } }));
children.push(p("Last updated " + d.updated + ". This file is rebuilt after every stage, and new findings are added at the end."));

const nF = d.findings.length;
const last = d.stages[d.stages.length - 1];
children.push(new Paragraph({ heading: HeadingLevel.HEADING_1, children: [new TextRun({ text: "Where things stand", font: FONT })] }));
children.push(p(`${last.theorems} machine-checked theorems after ${d.stages.length} stages. No sorry, no native_decide. Only the standard axioms (propext, Classical.choice, Quot.sound). ${nF} code findings, ${d.findings.filter((f) => !f.engine.startsWith("Not run")).length} of them reproduced with gfortran (copied lines or full runs), and ${d.observations.length} observations.`));

children.push(table([1400, 1500, 1700, 4760], ["Stage", "Date", "Theorems", "Scope and result"],
  d.stages.map((s) => [String(s.n), s.date, String(s.theorems), s.scope + " " + s.found])));
children.push(p(""));

children.push(new Paragraph({ heading: HeadingLevel.HEADING_1, children: [new TextRun({ text: "Findings at a glance", font: FONT })] }));
children.push(new Table({
  width: { size: W, type: WidthType.DXA },
  columnWidths: [600, 1300, 4260, 3200],
  rows: [
    new TableRow({ tableHeader: true, children: ["#", "Severity", "Finding", "Where"].map((h, i) => cell(h, [600, 1300, 4260, 3200][i], { bold: true, fill: "D9E2F3" })) }),
    ...d.findings.map((f) => new TableRow({ children: [
      cell(f.id, 600), cell(f.severity, 1300, { fill: sevFill[f.severity.split(" ")[0]] || "FFF2CC" }),
      cell(f.title, 4260), cell(f.where, 3200)] })),
  ],
}));
children.push(p(""));

children.push(new Paragraph({ heading: HeadingLevel.HEADING_1, children: [new TextRun({ text: "What is proved sound", font: FONT })] }));
d.proven.forEach((t) => children.push(bullet(t)));

children.push(new Paragraph({ heading: HeadingLevel.HEADING_1, children: [new TextRun({ text: "Findings in detail", font: FONT })] }));
for (const f of d.findings) {
  children.push(new Paragraph({ heading: HeadingLevel.HEADING_2,
    children: [new TextRun({ text: `${f.id}. ${f.title}`, font: FONT })] }));
  children.push(labelled("Severity:", `${f.severity}   (found in stage ${f.stage})`));
  children.push(labelled("Where:", f.where));
  children.push(labelled("The code as written:", ""));
  codeBlock(f.code).forEach((x) => children.push(x));
  children.push(labelled("Lean:", f.lean));
  children.push(labelled("Engine check:", f.engine));
  children.push(labelled("Impact:", f.impact));
  children.push(labelled("Fix:", f.fix));
}

children.push(new Paragraph({ heading: HeadingLevel.HEADING_1, children: [new TextRun({ text: "Observations (not defect claims)", font: FONT })] }));
for (const o of d.observations) {
  children.push(new Paragraph({ heading: HeadingLevel.HEADING_2, children: [new TextRun({ text: `${o.id}. ${o.title}`, font: FONT })] }));
  children.push(p(o.text));
}

children.push(new Paragraph({ heading: HeadingLevel.HEADING_1, children: [new TextRun({ text: "What this does not show", font: FONT })] }));
d.limits.forEach((t) => children.push(bullet(t)));

children.push(new Paragraph({ heading: HeadingLevel.HEADING_1, children: [new TextRun({ text: "AI use", font: FONT })] }));
children.push(p(d.ai));

const doc = new Document({
  creator: "Bob Dickinson",
  title: d.title,
  styles: {
    default: { document: { run: { font: FONT, size: 22 } } },
    paragraphStyles: [
      { id: "Title", name: "Title", basedOn: "Normal", run: { font: FONT, size: 40, bold: true, color: "1F3864" },
        paragraph: { spacing: { before: 0, after: 160 }, keepNext: true } },
      { id: "Heading1", name: "Heading 1", basedOn: "Normal", next: "Normal", quickFormat: true,
        run: { font: FONT, size: 30, bold: true, color: "1F3864" }, paragraph: { spacing: { before: 320, after: 140 }, keepNext: true, outlineLevel: 0 } },
      { id: "Heading2", name: "Heading 2", basedOn: "Normal", next: "Normal", quickFormat: true,
        run: { font: FONT, size: 24, bold: true, color: "2F5496" }, paragraph: { spacing: { before: 240, after: 100 }, keepNext: true, outlineLevel: 1 } },
    ],
  },
  numbering: { config: [{ reference: "bullets",
    levels: [{ level: 0, format: LevelFormat.BULLET, text: "•", alignment: AlignmentType.LEFT,
      style: { paragraph: { indent: { left: 540, hanging: 270 } } } }] }] },
  sections: [{
    properties: { page: { size: { width: 12240, height: 15840 }, margin: { top: 1440, right: 1440, bottom: 1440, left: 1440 } } },
    footers: { default: new Footer({ children: [new Paragraph({ alignment: AlignmentType.CENTER,
      children: [new TextRun({ text: "SWMM5+ Lean findings  |  page ", font: FONT, size: 16 }),
                 new TextRun({ children: [PageNumber.CURRENT], font: FONT, size: 16 })] })] }) },
    children,
  }],
});

Packer.toBuffer(doc).then((buf) => { fs.writeFileSync(outPath, buf); console.log("wrote " + outPath); });
