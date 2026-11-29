import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H1_R2

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R1.H1.R2
-- Credit: @kfrancis
--
-- All lines of A' pass through p, where F does not vanish. A zero x of F on such a line L is different
-- from p, so L is the line through p and x: two different lines of A' share no zero of F. Each line
-- carries at least two zeros in S, hence S has at least 2 * |A'| >= 2 * delta * |S| zeros of F.

open EuclideanGeometry MvPolynomial
open scoped Classical

namespace OMA.E101PencilCount

lemma line_eq (L : AffineSubspace ℝ ℝ²) (S : Set ℝ²) (hL : L ∈ linesWithPointsFor 4 S)
    (p x : ℝ²) (hp : p ∈ L) (hx : x ∈ L) (hne : p ≠ x) : line[ℝ, p, x] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  have hc : Collinear ℝ ((line[ℝ, a, b] : AffineSubspace ℝ ℝ²) : Set ℝ²) := by
    have h := collinear_pair ℝ a b
    unfold Collinear at h ⊢
    rw [← direction_affineSpan] at h
    exact h
  have h := hc.affineSpan_eq_of_ne hp hx hne
  rw [h, AffineSubspace.affineSpan_coe]

end OMA.E101PencilCount

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H1_R2.H2 := by
  intro δ hδ S F p hp A' hA hprop
  set Z := S.filter (fun x => eval (fun i => x i) F = 0) with hZ
  have hdisj : ∀ L ∈ A', ∀ L' ∈ A', L ≠ L' →
      Disjoint (Z.filter (fun x => x ∈ L)) (Z.filter (fun x => x ∈ L')) := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    apply hne
    have hxZ := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hpx : p ≠ x := by
      intro h
      rw [h] at hp
      exact hp hxZ
    have e1 := OMA.E101PencilCount.line_eq L _ (hprop L hL).2.1 p x (hprop L hL).1
      (Finset.mem_filter.mp hx).2 hpx
    have e2 := OMA.E101PencilCount.line_eq L' _ (hprop L' hL').2.1 p x (hprop L' hL').1
      (Finset.mem_filter.mp hx').2 hpx
    rw [← e1, ← e2]
  have hsub : A'.biUnion (fun L => Z.filter (fun x => x ∈ L)) ⊆ Z := by
    intro x hx
    obtain ⟨L, _, hxL⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hxL).1
  have hcard : 2 * A'.card ≤ Z.card := by
    calc 2 * A'.card = ∑ _L ∈ A', 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ L ∈ A', (Z.filter (fun x => x ∈ L)).card := Finset.sum_le_sum (fun L hL => by
          have h2 := (hprop L hL).2.2
          have e : S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)
              = Z.filter (fun x => x ∈ L) := by
            ext x
            simp only [hZ, Finset.mem_filter]
            tauto
          rw [← e]
          exact h2)
      _ = (A'.biUnion (fun L => Z.filter (fun x => x ∈ L))).card :=
        (Finset.card_biUnion (fun x hx y hy h => hdisj x hx y hy h)).symm
      _ ≤ Z.card := Finset.card_le_card hsub
  have h1 : (2 : ℝ) * A'.card ≤ Z.card := by exact_mod_cast hcard
  linarith
