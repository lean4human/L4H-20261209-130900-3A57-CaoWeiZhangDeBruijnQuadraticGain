import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.LiminfLimsup

/-- Length-`d` words over an alphabet of size `q`. -/
abbrev CaoWeiZhangDeBruijn.Word (q d : ℕ) := Fin d → Fin q

/-- The source of the edge encoded by a length-`d+1` word. -/
def CaoWeiZhangDeBruijn.source {q d : ℕ}
    (e : CaoWeiZhangDeBruijn.Word q (d + 1)) : CaoWeiZhangDeBruijn.Word q d :=
  fun i => e i.castSucc

/-- The target of the edge encoded by a length-`d+1` word. -/
def CaoWeiZhangDeBruijn.target {q d : ℕ}
    (e : CaoWeiZhangDeBruijn.Word q (d + 1)) : CaoWeiZhangDeBruijn.Word q d :=
  fun i => e i.succ

/-- The vertex sequence follows the retained edges at each step. -/
def CaoWeiZhangDeBruijn.IsWalk {q d k : ℕ}
    (edges : Finset (CaoWeiZhangDeBruijn.Word q (d + 1)))
    (w : Fin (k + 1) → CaoWeiZhangDeBruijn.Word q d) : Prop :=
  ∀ i : Fin k, ∃ e ∈ edges,
    CaoWeiZhangDeBruijn.source e = w i.castSucc ∧
      CaoWeiZhangDeBruijn.target e = w i.succ

/-- Walks of the same positive length and with the same endpoints coincide. -/
def CaoWeiZhangDeBruijn.PathUnique {q d : ℕ}
    (edges : Finset (CaoWeiZhangDeBruijn.Word q (d + 1))) : Prop :=
  ∀ (k : ℕ), 0 < k →
    ∀ w w' : Fin (k + 1) → CaoWeiZhangDeBruijn.Word q d,
      CaoWeiZhangDeBruijn.IsWalk edges w → CaoWeiZhangDeBruijn.IsWalk edges w' →
      w 0 = w' 0 → w (Fin.last k) = w' (Fin.last k) → w = w'

/-- The maximum number of retained edges in a path-unique subgraph. -/
noncomputable def CaoWeiZhangDeBruijn.gamma (q d : ℕ) : ℕ :=
  sSup {n | ∃ edges : Finset (CaoWeiZhangDeBruijn.Word q (d + 1)),
    CaoWeiZhangDeBruijn.PathUnique edges ∧ edges.card = n}

/-- By Theorem I.2 and Lemma III.2 this lower limit is the paper's `M(d)`. -/
noncomputable def CaoWeiZhangDeBruijn.density (d : ℕ) : ℝ :=
  Filter.liminf
    (fun q : ℕ => (CaoWeiZhangDeBruijn.gamma q d : ℝ) / (q : ℝ) ^ (d + 1))
    Filter.atTop

/-- Cao, Wei and Zhang, arXiv:2611.32249v1, Section V. -/
def wishpool_target_prop : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, 3 ≤ D ∧
    ∀ d : ℕ, D ≤ d →
      ((d : ℝ) - 1) / ((d : ℝ) + 1) + c / (d : ℝ) ^ 2 ≤
        CaoWeiZhangDeBruijn.density d
