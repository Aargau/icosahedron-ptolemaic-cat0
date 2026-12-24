Ancillary Zero-Float Exact Rational Verifier and Certificates
Manuscript: Sharp Ptolemaic and CAT(0) Metric Bounds on the Regular Icosahedron and Classification of All 20 Equilateral Triangle Maximizers
Author: Justin Bronder (Corabo Inc., ORCID: 0009-0006-0452-8314)

Files:
  - verify_icosahedron_exact.py : Standalone Python >= 3.10 standard-library-only exact rational verifier
  - certificates/               : 14 exact rational degree-2 S_3 Voronoi-strip certificates ([1/4, 13/2]) + 1 degree-3 I_h complement certificate (Omega_{13/2})
  - SHA256SUMS                  : SHA-256 digests of verifier and certificates

Command (zero third-party dependencies):
  python -I -B -S verify_icosahedron_exact.py --selftest
