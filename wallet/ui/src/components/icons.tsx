// Minimal line icons (24x24, stroke = currentColor) for navigation and actions.
// They are inline SVG so the bundle needs no icon font and each glyph inherits the text color.
import type { SVGProps } from "react";

const base = (p: SVGProps<SVGSVGElement>) => ({
  viewBox: "0 0 24 24",
  fill: "none",
  stroke: "currentColor",
  strokeWidth: 1.6,
  strokeLinecap: "round" as const,
  strokeLinejoin: "round" as const,
  ...p,
});

export const IconBalance = (p: SVGProps<SVGSVGElement>) => (
  <svg {...base(p)}><path d="M6 3h12l3 5-9 13L3 8z" /><path d="M3 8h18M9 3l-3 5 6 13 6-13-3-5" /></svg>
);
export const IconSend = (p: SVGProps<SVGSVGElement>) => (
  <svg {...base(p)}><line x1="6" y1="18" x2="18" y2="6" /><polyline points="9 6 18 6 18 15" /></svg>
);
export const IconBridge = (p: SVGProps<SVGSVGElement>) => (
  <svg {...base(p)}><circle cx="7" cy="12" r="3.2" /><line x1="11" y1="12" x2="20" y2="12" /><polyline points="17 9 20 12 17 15" /></svg>
);
export const IconReceive = (p: SVGProps<SVGSVGElement>) => (
  <svg {...base(p)}><line x1="18" y1="6" x2="6" y2="18" /><polyline points="15 18 6 18 6 9" /></svg>
);
export const IconHistory = (p: SVGProps<SVGSVGElement>) => (
  <svg {...base(p)}><circle cx="4" cy="6" r="1.1" /><circle cx="4" cy="12" r="1.1" /><circle cx="4" cy="18" r="1.1" /><line x1="9" y1="6" x2="20" y2="6" /><line x1="9" y1="12" x2="20" y2="12" /><line x1="9" y1="18" x2="20" y2="18" /></svg>
);
export const IconUtxos = (p: SVGProps<SVGSVGElement>) => (
  <svg {...base(p)}><ellipse cx="12" cy="6" rx="8" ry="3" /><path d="M4 6v6c0 1.7 3.6 3 8 3s8-1.3 8-3V6" /><path d="M4 12v6c0 1.7 3.6 3 8 3s8-1.3 8-3v-6" /></svg>
);
export const IconConsolidate = (p: SVGProps<SVGSVGElement>) => (
  <svg {...base(p)}><polygon points="12 2 2 7 12 12 22 7" /><polyline points="2 12 12 17 22 12" /><polyline points="2 17 12 22 22 17" /></svg>
);
export const IconSettings = (p: SVGProps<SVGSVGElement>) => (
  <svg {...base(p)}><circle cx="12" cy="12" r="3" /><path d="M12 2v3M12 19v3M2 12h3M19 12h3M4.9 4.9l2.1 2.1M16.9 16.9l2.1 2.1M19.1 4.9l-2.1 2.1M7 17l-2.1 2.1" /></svg>
);
export const IconLock = (p: SVGProps<SVGSVGElement>) => (
  <svg {...base(p)}><rect x="5" y="11" width="14" height="9" rx="2" /><path d="M8 11V7a4 4 0 0 1 8 0v4" /></svg>
);
export const IconKey = (p: SVGProps<SVGSVGElement>) => (
  <svg {...base(p)}><circle cx="8.5" cy="8.5" r="4.5" /><line x1="11.8" y1="11.8" x2="20" y2="20" /><line x1="17.5" y1="17.5" x2="19.5" y2="15.5" /><line x1="15" y1="15" x2="17" y2="13" /></svg>
);
export const IconFingerprint = (p: SVGProps<SVGSVGElement>) => (
  <svg {...base(p)}>
    <path d="M12 11v3a7 7 0 0 0 1 3.6" />
    <path d="M8.5 13v-1a3.5 3.5 0 0 1 7 0v2a9 9 0 0 0 .8 3.7" />
    <path d="M5.5 14v-2a6.5 6.5 0 0 1 11-4.7" />
    <path d="M6 18.5A11 11 0 0 1 5 14" />
    <path d="M9.5 19.5A8 8 0 0 1 8.5 16" />
  </svg>
);
