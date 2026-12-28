# Hilbert–Schmidt integral operators

Authors: Alex Burgin, Anastasios Fragkos, Michael T. Lacey, Dario Mena and Maria Carmen Reguera. [CantorSzemeredi, source](https://github.com/lacey-gatech/CantorSzemeredi/blob/d443965bcfc693d1b5d8bc72696c82e934a7b5ca/CantorSzemeredi/Port/Analysis/HilbertSchmidt.lean), commit d443965bcfc693d1b5d8bc72696c82e934a7b5ca, upstream Lean 4.35.0. The upstream file also credits the earlier d29e8f9. License Apache-2.0 in LICENSE. Unmodified source SHA256 c3aaebbaa9d7b5bb919e790bc84526293d1ad156d3fad61db945a5811f852865.

The port keeps the namespace and all theorem statements. The only changes are a provenance comment and replacement of deprecated eNorm spellings in proofs for Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The compactness result at the end of the file supersedes a historical TODO in its opening comment. Both versions compiled locally, only the adapted one is included here.

We use HilbertSchmidt.memLp_prod_mul and HilbertSchmidt.isCompactOperator_integralKernelL for the square of the transfer operator. Finite measures and a measurable, square-integrable complex kernel must be supplied. The one-step operator retains a shared record. The result does not assert compactness for that operator.
