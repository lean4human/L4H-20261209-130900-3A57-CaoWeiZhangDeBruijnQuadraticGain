-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S1.Words.DeBruijn.PathUnique

private theorem deBruijnGamma_eq (q d : ℕ) :
    CaoWeiZhangDeBruijn.gamma q d = D5.S1.Words.DeBruijn.PathUnique.gamma q d := by
  classical
  let sizes : Set ℕ := {n | ∃ edges : Finset (CaoWeiZhangDeBruijn.Word q (d + 1)),
    CaoWeiZhangDeBruijn.PathUnique edges ∧ edges.card = n}
  let candidates : Finset (Finset (CaoWeiZhangDeBruijn.Word q (d + 1))) :=
    Finset.univ.filter (D5.S1.Words.DeBruijn.PathUnique.IsPathUnique (q := q) (d := d))
  change sSup sizes = candidates.sup Finset.card
  have hnonempty : sizes.Nonempty := by
    refine ⟨0, ∅, ?_, by simp⟩
    intro k hk w w' hw
    obtain ⟨e, he, _, _⟩ := hw ⟨0, hk⟩
    exact (Finset.notMem_empty e he).elim
  have hbounded : BddAbove sizes := by
    refine ⟨Fintype.card (CaoWeiZhangDeBruijn.Word q (d + 1)), ?_⟩
    rintro n ⟨edges, _, rfl⟩
    exact Finset.card_le_univ edges
  apply le_antisymm
  · apply csSup_le hnonempty
    rintro n ⟨edges, hunique, rfl⟩
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunique⟩)
  · apply Finset.sup_le
    intro edges hedges
    exact le_csSup hbounded ⟨edges, (Finset.mem_filter.mp hedges).2, rfl⟩

private theorem deBruijn_bernoulli (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    calc
      1 + ((n : ℝ) + 1) * x ≤ (1 + (n : ℝ) * x) * (1 + x) := by
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x)]
      _ ≤ (1 + x) ^ n * (1 + x) := mul_le_mul_of_nonneg_right ih (by positivity)

-- Bernoulli's inequality shows that (n / (n + 1)) ^ (n + 1) increases for n ≥ 1.
private theorem deBruijn_ratio_step (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) / ((n : ℝ) + 1)) ^ (n + 1) ≤
      (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ (n + 2) := by
  let x := (n : ℝ)
  let r := x / (x + 1)
  let s := (x + 1) / (x + 2)
  let u := 1 / (x * (x + 2))
  change r ^ (n + 1) ≤ s ^ (n + 2)
  have hx : 0 < x := by
    dsimp [x]
    exact_mod_cast (show 0 < n by omega)
  have hx₁ : 0 < x + 1 := by positivity
  have hx₂ : 0 < x + 2 := by positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hratio : s = r * (1 + u) := by
    dsimp [r, s, u]
    field_simp [hx.ne', hx₁.ne', hx₂.ne'] <;> ring
  have hfactor : 1 ≤ (1 + (x + 1) * u) * s := by
    have heq : (1 + (x + 1) * u) * s = 1 + 1 / (x * (x + 2) ^ 2) := by
      dsimp [s, u]
      field_simp [hx.ne', hx₂.ne'] <;> ring
    rw [heq]
    exact le_add_of_nonneg_right (by positivity)
  have hbern := deBruijn_bernoulli u hu (n + 1)
  rw [Nat.cast_add, Nat.cast_one] at hbern
  change 1 + (x + 1) * u ≤ (1 + u) ^ (n + 1) at hbern
  have hpow : 1 ≤ (1 + u) ^ (n + 1) * s :=
    hfactor.trans (mul_le_mul_of_nonneg_right hbern hs)
  calc
    r ^ (n + 1) = r ^ (n + 1) * 1 := (mul_one _).symm
    _ ≤ r ^ (n + 1) * ((1 + u) ^ (n + 1) * s) :=
      mul_le_mul_of_nonneg_left hpow (pow_nonneg hr _)
    _ = s ^ (n + 1) * s := by rw [← mul_assoc, ← mul_pow, ← hratio]
    _ = s ^ (n + 2) := (pow_succ s (n + 1)).symm

private theorem deBruijn_ratio_bound (n : ℕ) (hn : 1 ≤ n) :
    (1 / 4 : ℝ) ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ (n + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hpos : 1 ≤ n
    · rw [Nat.cast_succ, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
      exact (ih hpos).trans (deBruijn_ratio_step n hpos)
    · have hn' : n = 0 := by omega
      subst n
      norm_num

private theorem deBruijn_quadratic_gain (d : ℕ) (hd : 1 ≤ d) :
    (1 / 4 : ℝ) / (d : ℝ) ^ 2 ≤ (d : ℝ) ^ (d - 1) / ((d : ℝ) + 1) ^ (d + 1) := by
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  apply (div_le_iff₀ (pow_pos hdpos 2)).mpr
  calc
    (1 / 4 : ℝ) ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ (d + 1) := deBruijn_ratio_bound d hd
    _ = (d : ℝ) ^ (d - 1) / ((d : ℝ) + 1) ^ (d + 1) * (d : ℝ) ^ 2 := by
      rw [div_pow, div_mul_eq_mul_div, ← pow_add, show d - 1 + 2 = d + 1 by omega]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨(1 / 4 : ℝ), by norm_num, 3, le_rfl, ?_⟩
  intro d hd
  have hd₁ : 1 ≤ d := by omega
  have hdensity :
      CaoWeiZhangDeBruijn.density d =
        Filter.liminf (fun q : ℕ => D5.S1.Words.DeBruijn.PathUnique.density q d)
          Filter.atTop := by
    unfold CaoWeiZhangDeBruijn.density D5.S1.Words.DeBruijn.PathUnique.density
    simp only [deBruijnGamma_eq]
  rw [hdensity]
  exact (add_le_add_left (deBruijn_quadratic_gain d hd₁) _).trans
    (D5.S1.Words.DeBruijn.PathUnique.result d hd₁)
