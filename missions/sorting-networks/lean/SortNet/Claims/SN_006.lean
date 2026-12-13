import SortNet.Statements.SN_006

namespace SortNet.Claims.SN_006

/-- Optimal 10-wire sorting network (Waksman/Green 29-comparator, depth-8 benchmark). -/
private def network : SortNet.Net 10 :=
  [(0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
   (0, 3), (5, 8), (1, 4), (6, 9),
   (0, 2), (3, 6), (7, 9),
   (0, 1), (2, 4), (5, 7), (8, 9),
   (1, 2), (3, 5), (4, 6), (7, 8),
   (1, 3), (4, 7), (2, 5), (6, 8),
   (2, 3), (4, 5), (6, 7),
   (3, 4), (5, 6)]

private def circuit (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bool) : List Bool :=
  -- Layer a: (0,5), (1,6), (2,7), (3,8), (4,9)
  let a0 := x0 && x5; let a5 := x0 || x5
  let a1 := x1 && x6; let a6 := x1 || x6
  let a2 := x2 && x7; let a7 := x2 || x7
  let a3 := x3 && x8; let a8 := x3 || x8
  let a4 := x4 && x9; let a9 := x4 || x9

  -- Layer b: (0,3), (5,8), (1,4), (6,9)
  let b0 := a0 && a3; let b3 := a0 || a3
  let b5 := a5 && a8; let b8 := a5 || a8
  let b1 := a1 && a4; let b4 := a1 || a4
  let b6 := a6 && a9; let b9 := a6 || a9

  -- Layer c: (0,2), (3,6), (7,9)
  let c0 := b0 && a2; let c2 := b0 || a2
  let c3 := b3 && b6; let c6 := b3 || b6
  let c7 := a7 && b9; let c9 := a7 || b9

  -- Layer d: (0,1), (2,4), (5,7), (8,9)
  let d0 := c0 && b1; let d1 := c0 || b1
  let d2 := c2 && b4; let d4 := c2 || b4
  let d5 := b5 && c7; let d7 := b5 || c7
  let d8 := b8 && c9; let d9 := b8 || c9

  -- Layer e: (1,2), (3,5), (4,6), (7,8)
  let e1 := d1 && d2; let e2 := d1 || d2
  let e3 := c3 && d5; let e5 := c3 || d5
  let e4 := d4 && c6; let e6 := d4 || c6
  let e7 := d7 && d8; let e8 := d7 || d8

  -- Layer f: (1,3), (4,7), (2,5), (6,8)
  let f1 := e1 && e3; let f3 := e1 || e3
  let f4 := e4 && e7; let f7 := e4 || e7
  let f2 := e2 && e5; let f5 := e2 || e5
  let f6 := e6 && e8; let f8 := e6 || e8

  -- Layer g: (2,3), (4,5), (6,7)
  let g2 := f2 && f3; let g3 := f2 || f3
  let g4 := f4 && f5; let g5 := f4 || f5
  let g6 := f6 && f7; let g7 := f6 || f7

  -- Layer h: (3,4), (5,6)
  let h3 := g3 && g4; let h4 := g3 || g4
  let h5 := g5 && g6; let h6 := g5 || g6
  [d0, f1, g2, h3, h4, h5, h6, g7, f8, d9]

private def ordered : List Bool → Bool
  | [] => true
  | false :: xs => ordered xs
  | true :: xs => xs.all id

private theorem ordered_pairwise (xs : List Bool) (h : ordered xs = true) :
    xs.Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases x with
    | false => exact .cons (fun y _ => Bool.false_le y) (ih h)
    | true =>
      have allTrue := List.all_eq_true.mp (show xs.all id = true from h)
      apply List.pairwise_of_forall_mem_list
      intro a _ b hb
      have : b = true := by
        rcases List.mem_cons.mp hb with h | h
        · exact h
        · exact allTrue b h
      simp [this]

private theorem certificate : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bool,
    ordered (circuit x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) = true := by
  decide +kernel

theorem optimal_10_sorter : SortNet.Statements.SN_006.Claim := by
  refine ⟨network, by decide, ?_⟩
  intro v
  have sorted : (List.ofFn (SortNet.evalBool network v)).Pairwise (· ≤ ·) :=
    ordered_pairwise _ (certificate (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9))
  intro i j hij hi
  rcases Nat.eq_or_lt_of_le hij with heq | hlt
  · exact Fin.ext heq ▸ hi
  · have h := sorted.rel_getElem_of_lt (by simp) (by simp) hlt
    simp only [List.getElem_ofFn] at h
    exact Bool.eq_true_of_true_le (hi ▸ h)

end SortNet.Claims.SN_006
