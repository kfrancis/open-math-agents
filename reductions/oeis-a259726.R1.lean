import OMAStatements.S_oeis_a259726

-- Reduction oeis-a259726.R1 of A259726: Numbers k such that [r[s*k]] > [s[r*k]], where r = sqrt(2), s=sqrt(3), and [ ] = floor.
-- Credit: @kfrancis
--
-- The statement is about the enumerations G, E, L of the three sign classes of f. It is reduced to
-- the natural densities of those classes:
--   H1  the three classes have natural densities, all positive (the equidistribution content:
--       with x = {sqrt 2 * k}, y = {sqrt 3 * k}, t = {sqrt 6 * k} one has
--       f k = floor (t - sqrt 3 * x) - floor (t - sqrt 2 * y), so the sign of f k is read off the
--       point (x, y, t) of the 3-torus, and 1, sqrt 2, sqrt 3, sqrt 6 are linearly independent
--       over the rationals);
--   H2  a general fact: if a set of positive integers has natural density d > 0, then its n-th
--       element divided by n tends to 1 / d.
-- The three classes partition the positive integers, so the densities add up to 1 (proved here),
-- which is the identity 1/g + 1/e + 1/el = 1.

namespace OMA.R_oeis_a259726_R1

open Filter OMA.S_oeis_a259726

/-- The three sign classes of `f` have positive natural densities. -/
def H1 : Prop :=
  ∃ dg de dl : ℝ, 0 < dg ∧ 0 < de ∧ 0 < dl ∧
    Tendsto (fun N : ℕ => (({k : ℕ | 1 ≤ k ∧ k ≤ N ∧ 0 < f k} : Set ℕ).ncard : ℝ) / N)
      atTop (nhds dg) ∧
    Tendsto (fun N : ℕ => (({k : ℕ | 1 ≤ k ∧ k ≤ N ∧ f k = 0} : Set ℕ).ncard : ℝ) / N)
      atTop (nhds de) ∧
    Tendsto (fun N : ℕ => (({k : ℕ | 1 ≤ k ∧ k ≤ N ∧ f k < 0} : Set ℕ).ncard : ℝ) / N)
      atTop (nhds dl)

/-- A set of positive integers of natural density `d > 0` has `n`-th element asymptotic to `n / d`. -/
def H2 : Prop :=
  ∀ (P : ℕ → Prop) (d : ℝ), 0 < d →
    Tendsto (fun N : ℕ => (({k : ℕ | 1 ≤ k ∧ k ≤ N ∧ P k} : Set ℕ).ncard : ℝ) / N)
      atTop (nhds d) →
    Tendsto (fun n : ℕ => (Nat.nth (fun k => 0 < k ∧ P k) (n - 1) : ℝ) / n) atTop (nhds (1 / d))

lemma count_split (N : ℕ) :
    ({k : ℕ | 1 ≤ k ∧ k ≤ N ∧ 0 < f k} : Set ℕ).ncard
      + ({k : ℕ | 1 ≤ k ∧ k ≤ N ∧ f k = 0} : Set ℕ).ncard
      + ({k : ℕ | 1 ≤ k ∧ k ≤ N ∧ f k < 0} : Set ℕ).ncard = N := by
  classical
  have conv : ∀ P : ℕ → Prop, ({k : ℕ | 1 ≤ k ∧ k ≤ N ∧ P k} : Set ℕ).ncard
      = ((Finset.Icc 1 N).filter P).card := by
    intro P
    have e : ({k : ℕ | 1 ≤ k ∧ k ≤ N ∧ P k} : Set ℕ) = ↑((Finset.Icc 1 N).filter P) := by
      ext k
      simp [and_assoc]
    rw [e, Set.ncard_coe_finset]
  rw [conv, conv, conv]
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl (g := fun _ => 1) (fun k _ => ?_)).trans (by simp)
  split_ifs <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259726.main := by
  rintro ⟨dg, de, dl, hg, he, hl, tg, te, tl⟩ h2
  refine ⟨1 / dg, 1 / de, 1 / dl, h2 (fun k => 0 < f k) dg hg tg, h2 (fun k => f k = 0) de he te,
    h2 (fun k => f k < 0) dl hl tl, ?_⟩
  have key : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds (dg + de + dl)) := by
    refine ((tg.add te).add tl).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (N : ℝ) ≠ 0 := by
      have : N ≠ 0 := by omega
      exact_mod_cast this
    rw [← add_div, ← add_div, div_eq_one_iff_eq hN']
    exact_mod_cast count_split N
  have hsum : dg + de + dl = 1 := tendsto_nhds_unique key tendsto_const_nhds
  rw [one_div_one_div, one_div_one_div, one_div_one_div]
  exact hsum

end OMA.R_oeis_a259726_R1
