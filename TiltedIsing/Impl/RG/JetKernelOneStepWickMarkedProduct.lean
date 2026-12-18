-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickMarkedRouting
import Mathlib.Tactic

/-! # Factorization of a split matching at its marked vertex -/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The Fourier normalization multiplying each split Wick line. -/
@[expose] noncomputable def jetWickSplitConstant : ℂ :=
  (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ)

/-- Keep the whole covariance on outside lines, the constant on split
loops, and the unit scalar on crossing lines. -/
@[expose] noncomputable def jetWickOutsideLine {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (σ : Equiv.Perm (Fin q))
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (k : Fin q) : ℂ :=
  if a.blackVertex (σ k) = i then
    if a.whiteVertex k = i then jetWickSplitConstant else 1
  else if a.whiteVertex k = i then 1
  else g (v (jetWickMatchedBlack σ k)) (v (jetWickMatchedWhite k))

/-- Each marked occurrence contributes its entire derivative row. -/
@[expose] noncomputable def jetWickMarkedOccurrenceValue {s q n : ℕ} {R : ℝ}
    {f : Fin 2 → ℂ → ℂ} (slices : JetShellSlicesAt R f) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (z : Fin q → Fin 2 × (ℤ × ℤ)) (j : Fin (q + q + n)) : ℂ :=
  if a.owner j = i then
    (((jetWickRouteMarkedLeg a i π σ v z j).low slices φ (v j).1.1).jet (v j).1.2).value
      (jetShellSite (v j).2)
  else 1

/-- The split matrix entry contains precisely the occurrence factors
assigned to the two ends of a complete matching edge. -/
@[expose] noncomputable def jetWickSplitLine {s q n : ℕ} {R : ℝ}
    {f : Fin 2 → ℂ → ℂ} (slices : JetShellSlicesAt R f) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (z : Fin q → Fin 2 × (ℤ × ℤ)) (k : Fin q) : ℂ :=
  jetWickOutsideLine a i σ (jetKernelOneStepShellPairing (jetShellMultiplierJets f)) v k *
    jetWickMarkedOccurrenceValue slices φ a i π σ v z (jetWickMatchedBlack σ k) *
    jetWickMarkedOccurrenceValue slices φ a i π σ v z (jetWickMatchedWhite k)

/-- Crossing and outside rows keep the original covariance. The loop
case is expanded separately over its flavor and splitting site. -/
theorem jetWickSplitLine_eq_pairing_of_not_loop {s q n : ℕ} {R : ℝ}
    {f : Fin 2 → ℂ → ℂ} (slices : JetShellSlicesAt R f) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (z : Fin q → Fin 2 × (ℤ × ℤ)) (k : Fin q)
    (h : ¬(a.blackVertex (σ k) = i ∧ a.whiteVertex k = i)) :
    jetWickSplitLine slices φ a i π σ v z k =
      jetKernelOneStepShellPairing (jetShellMultiplierJets f)
        (v (jetWickMatchedBlack σ k)) (v (jetWickMatchedWhite k)) := by
  have hb : a.owner (Fin.castAdd n (Fin.castAdd q (σ k))) = a.blackVertex (σ k) := rfl
  have hw : a.owner (Fin.castAdd n (Fin.natAdd q k)) = a.whiteVertex k := rfl
  by_cases h₁ : a.blackVertex (σ k) = i <;> by_cases h₂ : a.whiteVertex k = i
  · exact False.elim (h ⟨h₁, h₂⟩)
  all_goals
    simp only [jetWickSplitLine, jetWickOutsideLine, jetWickMarkedOccurrenceValue,
      jetWickMatchedBlack, jetWickMatchedWhite, hb, hw, h₁, h₂, ite_true, ite_false,
      jetWickRouteMarkedLeg, Fin.addCases_left, Fin.addCases_right, Equiv.symm_apply_apply,
      mul_one, one_mul]
  · rw [JetWickMarkedLeg.low_jet]
    rfl
  · rw [JetWickMarkedLeg.low_jet]
    rfl

/-- On a loop both ends belong to the marked vertex and the two routed
tests share the chosen flavor and splitting site. -/
theorem jetWickSplitLine_eq_loop_tests {s q n : ℕ} {R : ℝ}
    {f : Fin 2 → ℂ → ℂ} (slices : JetShellSlicesAt R f) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (z : Fin q → Fin 2 × (ℤ × ℤ)) (k : Fin q)
    (hb : a.blackVertex (σ k) = i) (hw : a.whiteVertex k = i) :
    let x := v (jetWickMatchedBlack σ k)
    let y := v (jetWickMatchedWhite k)
    jetWickSplitLine slices φ a i π σ v z k =
      jetWickSplitConstant *
        (((JetWickMarkedLeg.splitBlack (z k).1 (z k).2).low slices φ x.1.1).jet x.1.2).value
          (jetShellSite x.2) *
        (((JetWickMarkedLeg.splitWhite (z k).1 (z k).2).low slices φ y.1.1).jet y.1.2).value
          (jetShellSite y.2) := by
  have h₁ : a.owner (Fin.castAdd n (Fin.castAdd q (σ k))) = a.blackVertex (σ k) := rfl
  have h₂ : a.owner (Fin.castAdd n (Fin.natAdd q k)) = a.whiteVertex k := rfl
  simp only [jetWickSplitLine, jetWickOutsideLine, jetWickMarkedOccurrenceValue, h₁, h₂,
    hb, hw, ite_true, jetWickMatchedBlack, jetWickMatchedWhite, jetWickRouteMarkedLeg,
    Fin.addCases_left, Fin.addCases_right, Equiv.symm_apply_apply]

/-- Product over a single complete word, in the original field order,
is the product over its occurrence set. -/
theorem jetWick_prod_word_eq_prod_owned {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N) (i : Fin s) {M : Type*} [CommMonoid M]
    (g : Fin N → M) :
    (∏ j : Fin N, if a.owner j = i then g j else 1) =
      ∏ k : Fin (a.words i).length, g ((a.words i).get k) := by
  rw [← Finset.prod_filter]
  symm
  apply Finset.prod_bij (fun j _ => (a.words i).get j)
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.support i _ (List.get_mem _ j)⟩
  · intro j _ k _ h
    exact (a.word_nodup i).injective_get h
  · intro j hj
    have h := a.get_wordSlot j
    have hi := (Finset.mem_filter.mp hj).2
    subst i
    exact ⟨a.wordSlot j, Finset.mem_univ _, h⟩
  · intro j _
    rfl

/-- The signed input product, with the marked word removed, times
the permutation sign and all factors whose legs lie outside that word.
This coefficient does not include any marked labels or positions. -/
@[expose] noncomputable def jetWickMarkedCoefficient
    {p : Fin 2 → ℝ × ℝ} {s q n : ℕ} {R : ℝ}
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (mask : (j : Fin s) → (Fin (a.words j).length → JetLeg) → Prop)
    (K : Fin s → JetKernel p) (φ : JetLowFamily R n)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) : ℂ :=
  (Equiv.Perm.sign σ : ℂ) *
    (∏ j : Fin s, if j = i then 1 else
      jetKernelOneStepMaskedInput a mask K j (fun t => (v ((a.words j).get t)).1)
        (fun t => (v ((a.words j).get t)).2)) *
    (∏ k : Fin q, jetWickOutsideLine a i σ g v k) *
    (∏ j : Fin n, if a.owner (Fin.natAdd (q + q) j) = i then 1 else
      φ.jetValue (π j) (v (Fin.natAdd (q + q) j)).1 (v (Fin.natAdd (q + q) j)).2)

/-- Factor the matching with split loop rows into an outside
coefficient and the full marked kernel with one test per occurrence. -/
theorem jetWick_marked_product_factor
    {p : Fin 2 → ℝ × ℝ} {s q n : ℕ} {R : ℝ}
    {f : Fin 2 → ℂ → ℂ} (slices : JetShellSlicesAt R f) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (mask : (j : Fin s) → (Fin (a.words j).length → JetLeg) → Prop)
    (K : Fin s → JetKernel p) (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (z : Fin q → Fin 2 × (ℤ × ℤ)) :
    jetKernelOneStepInputProduct a (jetKernelOneStepMaskedInput a mask K) v *
      ((Equiv.Perm.sign σ : ℂ) * ∏ k, jetWickSplitLine slices φ a i π σ v z k) *
        (∏ j : Fin n, φ.jetValue (π j) (v (Fin.natAdd (q + q) j)).1
          (v (Fin.natAdd (q + q) j)).2) =
      jetWickMarkedCoefficient (jetKernelOneStepShellPairing (jetShellMultiplierJets f))
        a i mask K φ π σ v *
      (jetKernelOneStepMaskedInput a mask K i (fun t => (v ((a.words i).get t)).1)
        (fun t => (v ((a.words i).get t)).2) *
        ∏ t : Fin (a.words i).length,
          let j := (a.words i).get t
          (((jetWickRouteMarkedLeg a i π σ v z j).low slices φ (v j).1.1).jet
            (v j).1.2).value (jetShellSite (v j).2)) := by
  let d := jetWickMarkedOccurrenceValue slices φ a i π σ v z
  let ext (j : Fin n) := φ.jetValue (π j) (v (Fin.natAdd (q + q) j)).1
    (v (Fin.natAdd (q + q) j)).2
  let o (j : Fin n) := if a.owner (Fin.natAdd (q + q) j) = i then 1 else ext j
  have hext : (∏ j, ext j) = (∏ j, d (Fin.natAdd (q + q) j)) * ∏ j, o j := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : a.owner (Fin.natAdd (q + q) j) = i
    · simp only [d, o, jetWickMarkedOccurrenceValue, h, ite_true, mul_one,
        jetWickRouteMarkedLeg, Fin.addCases_right]
      rfl
    · simp only [d, o, jetWickMarkedOccurrenceValue, h, ite_false, one_mul]
  have hwords :
      (∏ b : Fin q, d (jetWickMatchedBlack σ b)) *
        (∏ k : Fin q, d (jetWickMatchedWhite k)) *
        (∏ j : Fin n, d (Fin.natAdd (q + q) j)) = ∏ j, d j := by
    simp only [jetWickMatchedBlack]
    rw [Equiv.prod_comp σ (fun j => d (Fin.castAdd n (Fin.castAdd q j)))]
    simp only [Fin.prod_univ_add, jetWickMatchedWhite]
  have hmarked := jetWick_prod_word_eq_prod_owned a i
    (fun j => (((jetWickRouteMarkedLeg a i π σ v z j).low slices φ (v j).1.1).jet
      (v j).1.2).value (jetShellSite (v j).2))
  change (∏ j, d j) = _ at hmarked
  let A (j : Fin s) := jetKernelOneStepMaskedInput a mask K j
    (fun t => (v ((a.words j).get t)).1) (fun t => (v ((a.words j).get t)).2)
  have hinput : (∏ j, A j) = A i * ∏ j, (if j = i then 1 else A j) := by
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i) A]
    congr 1
    have he : Finset.univ \ {i} = Finset.univ.filter (· ≠ i) := by ext; simp
    rw [he, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = i <;> simp [hj]
  unfold jetKernelOneStepInputProduct jetWickMarkedCoefficient
  simp only [jetWickSplitLine, Finset.prod_mul_distrib]
  change (∏ j, A j) * (_ * ((_ *
    (∏ b : Fin q, d (jetWickMatchedBlack σ b))) * (∏ k : Fin q, d (jetWickMatchedWhite k)))) *
    (∏ j, ext j) = _
  rw [hext, hinput, ← hmarked, ← hwords]
  ring

end TiltedIsing.Impl.RG
