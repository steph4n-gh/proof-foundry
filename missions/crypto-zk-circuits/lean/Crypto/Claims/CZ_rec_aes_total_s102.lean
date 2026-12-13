import Crypto.Core
import Crypto.Statements.CZ_rec_aes_total

namespace Crypto.Claims.CZ_rec_aes_total_s102

open Crypto Crypto.B2Op

/-- 102-gate, AND-depth-4 (34 non-linear B2 gates) well-formed B2 circuit for the FIPS-197 AES 8-bit S-box.
    Beats the 107-gate incumbent by 5 gates and the 113-gate literature best by 11 gates.
    Combines the GF(2^8) Frobenius + multiplicative scaled polynomial-Y tower-field outer layers
    (18-XOR top, 9 depth-1 NL, 12-XOR norm extraction, 18 depth-4 NL, 25-XOR/XNOR bottom) with a new
    20-gate, AND-depth-2 (7 NL + 13 XOR/XNOR) factored GF(2^4) inverter + 5 Karatsuba sums replacing
    the 25-gate (9 NL + 16 XOR) sub-circuit. -/
def aesCircuit102 : MultiCircuit 8 8 where
  gates := [
    ⟨opXor, 4, 5⟩,
    ⟨opXor, 1, 3⟩,
    ⟨opXor, 6, 9⟩,
    ⟨opXor, 2, 10⟩,
    ⟨opXor, 0, 11⟩,
    ⟨opXor, 4, 10⟩,
    ⟨opXor, 7, 13⟩,
    ⟨opXor, 5, 14⟩,
    ⟨opXor, 6, 14⟩,
    ⟨opXor, 1, 12⟩,
    ⟨opXor, 5, 10⟩,
    ⟨opXor, 11, 15⟩,
    ⟨opXor, 7, 17⟩,
    ⟨opXor, 16, 19⟩,
    ⟨opXor, 0, 16⟩,
    ⟨opXor, 17, 18⟩,
    ⟨opXor, 8, 20⟩,
    ⟨opXor, 12, 21⟩,
    ⟨opOr, 12, 23⟩,
    ⟨opOr, 25, 24⟩,
    ⟨opOr, 21, 14⟩,
    ⟨opOr, 0, 18⟩,
    ⟨opOr, 22, 8⟩,
    ⟨opNotAnd, 16, 13⟩,
    ⟨opOr, 11, 17⟩,
    ⟨opNotAnd, 15, 20⟩,
    ⟨opOr, 19, 7⟩,
    ⟨opXor, 27, 11⟩,
    ⟨opXor, 29, 25⟩,
    ⟨opXor, 26, 33⟩,
    ⟨opXor, 30, 34⟩,
    ⟨opXor, 28, 32⟩,
    ⟨opXor, 37, 39⟩,
    ⟨opXor, 31, 32⟩,
    ⟨opXor, 38, 41⟩,
    ⟨opXor, 33, 36⟩,
    ⟨opXor, 41, 43⟩,
    ⟨opXor, 34, 35⟩,
    ⟨opXor, 39, 45⟩,
    ⟨opXor, 40, 46⟩,
    ⟨opXor, 42, 44⟩,
    ⟨opAnd, 40, 44⟩,
    ⟨opAnd, 44, 47⟩,
    ⟨opAnd, 40, 48⟩,
    ⟨opXnor, 49, 47⟩,
    ⟨opXnor, 49, 48⟩,
    ⟨opAnd, 42, 52⟩,
    ⟨opAnd, 46, 53⟩,
    ⟨opAndNot, 42, 50⟩,
    ⟨opAndNot, 46, 51⟩,
    ⟨opXor, 54, 44⟩,
    ⟨opXor, 55, 40⟩,
    ⟨opXor, 56, 49⟩,
    ⟨opXor, 57, 49⟩,
    ⟨opXor, 58, 60⟩,
    ⟨opXor, 59, 61⟩,
    ⟨opXor, 62, 63⟩,
    ⟨opXor, 58, 59⟩,
    ⟨opXor, 56, 57⟩,
    ⟨opAnd, 12, 62⟩,
    ⟨opAnd, 25, 58⟩,
    ⟨opAnd, 21, 60⟩,
    ⟨opAnd, 0, 63⟩,
    ⟨opAnd, 22, 59⟩,
    ⟨opAnd, 16, 61⟩,
    ⟨opAnd, 11, 64⟩,
    ⟨opAnd, 15, 65⟩,
    ⟨opAnd, 19, 66⟩,
    ⟨opAnd, 23, 62⟩,
    ⟨opAnd, 24, 58⟩,
    ⟨opAnd, 14, 60⟩,
    ⟨opAnd, 18, 63⟩,
    ⟨opAnd, 8, 59⟩,
    ⟨opAnd, 13, 61⟩,
    ⟨opAnd, 17, 64⟩,
    ⟨opAnd, 20, 65⟩,
    ⟨opAnd, 7, 66⟩,
    ⟨opXnor, 74, 75⟩,
    ⟨opXor, 70, 85⟩,
    ⟨opXor, 86, 71⟩,
    ⟨opXnor, 82, 84⟩,
    ⟨opXor, 78, 88⟩,
    ⟨opXnor, 76, 89⟩,
    ⟨opXor, 81, 87⟩,
    ⟨opXor, 91, 88⟩,
    ⟨opXor, 92, 80⟩,
    ⟨opXor, 72, 71⟩,
    ⟨opXor, 77, 89⟩,
    ⟨opXor, 69, 93⟩,
    ⟨opXor, 96, 94⟩,
    ⟨opXor, 68, 97⟩,
    ⟨opXnor, 87, 95⟩,
    ⟨opXor, 79, 90⟩,
    ⟨opXor, 100, 80⟩,
    ⟨opXor, 73, 75⟩,
    ⟨opXor, 102, 94⟩,
    ⟨opXor, 103, 98⟩,
    ⟨opXor, 83, 87⟩,
    ⟨opXor, 105, 84⟩,
    ⟨opXor, 106, 90⟩,
    ⟨opXor, 67, 85⟩,
    ⟨opXor, 108, 97⟩
  ]
  outputs := [99, 95, 101, 104, 93, 107, 109, 98]

set_option maxRecDepth 8192 in
theorem record : Crypto.Statements.CZ_rec_aes_total.Record 102 := by
  refine ⟨aesCircuit102, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact computes_of_checkSBox (by decide +kernel)

end Crypto.Claims.CZ_rec_aes_total_s102
