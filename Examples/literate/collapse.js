const blocks = [...document.querySelectorAll('.code-box > code.block')];
const markers = [];
for (const span of document.querySelectorAll('.code-content .comment.line')) {
  const m = span.textContent.match(/^\s*(end\s+)?collapse(?::\s*(.*?))?\s*$/);
  if (!m) continue;
  const prev = span.previousElementSibling;
  const first = prev?.matches('.comment.delimiter') ? prev : span;
  const k = blocks.filter(b => b.compareDocumentPosition(span) & Node.DOCUMENT_POSITION_FOLLOWING).length;
  const block = blocks[k - 1];
  let leading = false;
  if (block?.contains(span)) {
    const r = document.createRange();
    r.setStart(block, 0);
    r.setEndBefore(first);
    leading = !r.toString().trim();
  }
  markers.push({ end: !!m[1], title: m[2] || 'Details', at: leading ? k - 1 : k, first, span });
}

const strip = ({ first, span }) => {
  const next = span.nextElementSibling;
  if (next?.matches('.inter-text')) {
    next.textContent = next.textContent.replace(/^\n/, '');
    if (!next.textContent) next.remove();
  } else if (first.previousElementSibling?.matches('.inter-text')) {
    first.previousElementSibling.remove();
  }
  first.remove();
  span.remove();
};

for (let i = 0; i < markers.length; i++) {
  const open = markers[i];
  const close = markers[i + 1];
  if (open.end) {
    console.error('collapse: `-- end collapse` without a matching `-- collapse`');
    continue;
  }
  if (!close?.end) {
    console.error(`collapse: \`-- collapse: ${open.title}\` has no \`-- end collapse\``);
    continue;
  }
  i++;
  const start = blocks[open.at];
  const box = start?.parentElement;
  if (close.at <= open.at || blocks[close.at - 1].parentElement !== box) {
    console.error(`collapse: \`-- collapse: ${open.title}\` must enclose commands within one code box`);
    continue;
  }
  strip(open);
  strip(close);
  const stop = blocks[close.at];
  const kids = [...box.childNodes];
  const to = stop?.parentElement === box ? kids.indexOf(stop) : kids.length;
  const details = document.createElement('details');
  details.className = 'imports-list';
  const summary = document.createElement('summary');
  summary.textContent = open.title;
  const body = document.createElement('div');
  body.className = 'imports-code';
  body.append(...kids.slice(kids.indexOf(start), to));
  details.append(summary, body);
  const rest = box.cloneNode(false);
  rest.append(...kids.slice(to));
  box.after(details, rest);
  for (const b of [box, rest]) if (!b.children.length) b.remove();
}
