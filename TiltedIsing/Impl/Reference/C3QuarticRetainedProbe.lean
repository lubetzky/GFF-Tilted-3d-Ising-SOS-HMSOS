-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularRetainedProbe
public import TiltedIsing.Impl.Reference.C3QuarticRestorePhase
import all TiltedIsing.Impl.Reference.C3QuarticRestorePhase
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! # The ordered retained quartic Fourier coordinate of the C.3 restart -/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The two chiralities and both field types at the common mode of a
retained quartic test. -/
@[expose] noncomputable def packet7C3QuarticSupport (c L : ℝ) (n : ℤ × ℤ) (hn : n ∈ irModes c L) :
    Finset (Fin (4 * irDim c L)) :=
  let A := irEquiv c L (⟨n, hn⟩, 1)
  let B := irEquiv c L (⟨n, hn⟩, -1)
  {phiIdx A false, phiIdx A true, phiIdx B false, phiIdx B true}

theorem packet7C3QuarticSupport_card (c L : ℝ) (n : ℤ × ℤ) (hn : n ∈ irModes c L) :
    (packet7C3QuarticSupport c L n hn).card = 4 := by
  let A := irEquiv c L (⟨n, hn⟩, 1)
  let B := irEquiv c L (⟨n, hn⟩, -1)
  have hAB : A ≠ B := by
    intro he
    have hw := congrArg Prod.snd ((irEquiv c L).injective he)
    exact (by decide : (1 : ℤˣ) ≠ -1) hw
  change ({phiIdx A false, phiIdx A true, phiIdx B false, phiIdx B true} : Finset _).card = 4
  simp [phiIdx_inj, hAB]

private noncomputable def quarticCommonModeVector
    (c L : ℝ) (n : ℤ × ℤ) (hn : n ∈ irModes c L) (β : Bool × Bool) : Gen (irDim c L) :=
  let j := irEquiv c L (⟨n, hn⟩, if β.1 then 1 else -1)
  (if β.2 then (-1 : ℂ) else 1) • Pi.single (phiIdx j (!β.2)) 1

/-- The signed exterior coefficient of the four ordered field labels
at the common mode. This depends on their allocation, with the sign
of each inverse field conversion included. -/
noncomputable def packet7C3QuarticLabelSign
    (c L : ℝ) (n : ℤ × ℤ) (hn : n ∈ irModes c L) (β : Fin 4 → Bool × Bool) : ℂ :=
  (basis _).coord (packet7C3QuarticSupport c L n hn)
    (ExteriorAlgebra.ιMulti ℂ 4 (quarticCommonModeVector c L n hn ∘ β))

private noncomputable def quarticCoordinateProjection {m : ℕ} (S : Finset (Fin (4*m))) :
    Gen m →ₗ[ℂ] Gen m :=
  (Pi.basisFun ℂ (Fin (4*m))).constr ℂ
    (fun j => if j ∈ S then (Pi.basisFun ℂ (Fin (4*m))) j else 0)

private theorem quarticCoordinateProjection_basis {m : ℕ} (S : Finset (Fin (4*m)))
    (j : Fin (4*m)) :
    quarticCoordinateProjection S ((Pi.basisFun ℂ (Fin (4*m))) j) =
      if j ∈ S then (Pi.basisFun ℂ (Fin (4*m))) j else 0 :=
  Module.Basis.constr_basis _ _ _ _

private theorem quarticCoord_map_projection {m : ℕ} (S : Finset (Fin (4*m))) (x : Alg m) :
    (basis m).coord S (ExteriorAlgebra.map (quarticCoordinateProjection S) x) =
      (basis m).coord S x := by
  classical
  have h : ((basis m).coord S).comp (ExteriorAlgebra.map (quarticCoordinateProjection S)).toLinearMap =
      (basis m).coord S := by
    apply (basis m).ext
    intro U
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    have hword : basis m U =
        ExteriorAlgebra.ιMulti ℂ U.card
          (fun j => (Pi.basisFun ℂ (Fin (4*m))) (U.orderEmbOfFin rfl j)) := by
      rw [basis, ExteriorAlgebra.basis_apply_ofCard _ rfl,
        ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
      rfl
    have hmap : ExteriorAlgebra.map (quarticCoordinateProjection S) (basis m U) =
        if U ⊆ S then basis m U else 0 := by
      rw [hword, ExteriorAlgebra.map_apply_ιMulti]
      by_cases hU : U ⊆ S
      · rw [ite_eq_left hU]
        congr 1
        funext j
        simp only [Function.comp_apply, quarticCoordinateProjection_basis,
          ite_eq_left (hU (U.orderEmbOfFin_mem rfl j))]
      · rw [ite_eq_right hU]
        obtain ⟨j, hj, hjs⟩ := Finset.not_subset.mp hU
        have hr : j ∈ Set.range (U.orderEmbOfFin rfl) := by simpa using hj
        obtain ⟨i, rfl⟩ := hr
        apply (ExteriorAlgebra.ιMulti ℂ U.card).map_coord_zero i
        simp only [Function.comp_apply, quarticCoordinateProjection_basis, ite_eq_right hjs]
    rw [hmap]
    by_cases hU : U ⊆ S
    · rw [ite_eq_left hU]
    · rw [ite_eq_right hU, map_zero]
      have hne : S ≠ U := fun he => hU (he ▸ Finset.Subset.rfl)
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne, hne]
  exact LinearMap.congr_fun h x

private theorem quarticProjection_retainedProbe
    (c L T : ℝ) (a : ℂ) (n : ℤ × ℤ) (hn : n ∈ irModes c L) (β : Bool × Bool) (x : ℝ × ℝ) :
    quarticCoordinateProjection (packet7C3QuarticSupport c L n hn)
      (packet7C3RetainedPositionProbe c L T a β x) =
      (a⁻¹ * ((T : ℂ)^2)⁻¹ *
        Complex.exp (referenceDensityTorusRawFourierPhase T n (if β.2 then x else -x))) •
        quarticCommonModeVector c L n hn β := by
  classical
  let S := packet7C3QuarticSupport c L n hn
  let j₀ : IRPair c L := (⟨n, hn⟩, if β.1 then 1 else -1)
  let p (j : IRPair c L) := phiIdx (irEquiv c L j) (!β.2)
  have hp (j : IRPair c L) : p j ∈ S ↔ j.1.val = n := by
    rcases j with ⟨⟨u, hu⟩, w⟩
    rcases Int.units_eq_one_or w with rfl | rfl <;>
      cases hb : β.2 <;>
      simp [p, S, packet7C3QuarticSupport, hb, phiIdx_inj]
  have hj (j : IRPair c L) : (j.1.val = n ∧ decide (j.2 = 1) = β.1) ↔ j = j₀ := by
    rcases j with ⟨⟨u, hu⟩, w⟩
    rcases Int.units_eq_one_or w with rfl | rfl <;>
      cases hb : β.1 <;> simp [j₀, hb]
  have hproj (j : IRPair c L) :
      quarticCoordinateProjection S (Pi.single (p j) (1 : ℂ) : Gen (irDim c L)) =
        if j.1.val = n then Pi.single (p j) 1 else 0 := by
    rw [← Pi.basisFun_apply, quarticCoordinateProjection_basis]
    simp only [hp]
  unfold packet7C3RetainedPositionProbe
  simp only [map_sum, map_smul]
  change (∑ j : IRPair c L, _ • (_ • quarticCoordinateProjection S
    (Pi.single (p j) 1))) = _
  simp only [hproj]
  rw [Finset.sum_eq_single j₀]
  · have h₀ : j₀.1.val = n ∧ decide (j₀.2 = 1) = β.1 := (hj j₀).mpr rfl
    simp only [h₀.2, ite_true, j₀, p, quarticCommonModeVector, smul_smul]
    cases β.2 <;> simp <;> ring
  · intro j _ hjne
    by_cases h : j.1.val = n
    · have hc : decide (j.2 = 1) ≠ β.1 := fun he => hjne ((hj j).mp ⟨h,he⟩)
      simp [hc]
    · simp [h]
  · simp

/-- Each ordered quartic term of the physical retained probe factors
into its exterior sign and its four antiperiodic phases. Every field
contributes exactly one inverse conversion and one inverse area. -/
theorem packet7C3RetainedPositionProbe_quartic
    (c L T : ℝ) (a : ℂ) (n : ℤ × ℤ) (hn : n ∈ irModes c L)
    (β : Fin 4 → Bool × Bool) (x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) :
    (basis _).coord (packet7C3QuarticSupport c L n hn)
      (ExteriorAlgebra.ιMulti ℂ 4
        (fun i => packet7C3RetainedPositionProbe c L T a (β i) (x (.inl i)))) =
      (a⁻¹ * ((T : ℂ)^2)⁻¹)^4 *
        (packet7C3QuarticLabelSign c L n hn β *
          packet7C3QuarticFourierPhase T n (fun i => (β i).2) x) := by
  rw [← quarticCoord_map_projection, ExteriorAlgebra.map_apply_ιMulti]
  simp only [Function.comp_def, quarticProjection_retainedProbe, AlternatingMap.map_smul_univ,
    map_smul, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, packet7C3QuarticLabelSign, packet7C3QuarticFourierPhase]
  ring

/-- Repeated labels give zero before any cutoff limit. An injective
allocation exhausts the four labels and is therefore balanced. -/
theorem packet7C3QuarticLabelSign_zero_or_balanced
    (c L : ℝ) (n : ℤ × ℤ) (hn : n ∈ irModes c L) (β : Fin 4 → Bool × Bool) :
    packet7C3QuarticLabelSign c L n hn β = 0 ∨
      (∑ i, if (β i).2 then (1 : ℂ) else -1) = 0 := by
  classical
  by_cases h : Function.Injective β
  · right
    have hbij : Function.Bijective β :=
      (Fintype.bijective_iff_injective_and_card β).mpr ⟨h, by decide⟩
    let e := Equiv.ofBijective β hbij
    calc
      _ = ∑ b : Bool × Bool, if b.2 then (1 : ℂ) else -1 :=
        Fintype.sum_equiv e _ _ fun _ => rfl
      _ = _ := by
        have hBool : (Finset.univ : Finset Bool) = {false, true} := by decide
        simp [Fintype.sum_prod_type, hBool]
  · left
    unfold packet7C3QuarticLabelSign
    rw [(ExteriorAlgebra.ιMulti ℂ 4).map_eq_zero_of_not_injective _ (fun hinj =>
      h (Function.Injective.of_comp hinj)), map_zero]

private def quarticOrderedLabels : Fin 4 → Bool × Bool :=
  ![(true, false), (true, true), (false, false), (false, true)]

private theorem quarticLabelSign_ordered
    (c L : ℝ) (n : ℤ × ℤ) (hn : n ∈ irModes c L) :
    packet7C3QuarticLabelSign c L n hn quarticOrderedLabels = 1 := by
  let A := irEquiv c L (⟨n, hn⟩, 1)
  let B := irEquiv c L (⟨n, hn⟩, -1)
  have hAB : A ≠ B := by
    intro he
    exact (by decide : (1 : ℤˣ) ≠ -1) (congrArg Prod.snd ((irEquiv c L).injective he))
  let v : Fin 4 → Gen (irDim c L) :=
    ![Pi.single (phiIdx A true) 1, -(Pi.single (phiIdx A false) 1),
      Pi.single (phiIdx B true) 1, -(Pi.single (phiIdx B false) 1)]
  have hv : quarticCommonModeVector c L n hn ∘ quarticOrderedLabels = v := by
    funext i
    fin_cases i <;> simp [quarticCommonModeVector, quarticOrderedLabels, v, A, B]
  have hword : ExteriorAlgebra.ιMulti ℂ 4 v =
      phi true A * phi false A * phi true B * phi false B := by
    simp [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, v, phi, gen, mul_assoc]
  rw [packet7C3QuarticLabelSign, hv, hword, phi_quad_eq_basis hAB]
  change (basis _).coord (packet7C3QuarticSupport c L n hn)
    ((basis _) (packet7C3QuarticSupport c L n hn)) = 1
  simp

/-- The exterior sign of a four-label allocation is independent of the
period and common mode. The comparison uses the same positively ordered
two-chirality quartic in both carriers. -/
theorem packet7C3QuarticLabelSign_eq
    (c L c' L' : ℝ) (n n' : ℤ × ℤ) (hn : n ∈ irModes c L) (hn' : n' ∈ irModes c' L')
    (β : Fin 4 → Bool × Bool) :
    packet7C3QuarticLabelSign c L n hn β = packet7C3QuarticLabelSign c' L' n' hn' β := by
  classical
  by_cases hβ : Function.Injective β
  · have hbij : Function.Bijective β :=
      (Fintype.bijective_iff_injective_and_card β).mpr ⟨hβ, by decide⟩
    let e := Equiv.ofBijective quarticOrderedLabels (by decide : Function.Bijective quarticOrderedLabels)
    let σ : Equiv.Perm (Fin 4) := (Equiv.ofBijective β hbij).trans e.symm
    have hσ : β = quarticOrderedLabels ∘ σ := by
      funext i
      exact (e.apply_symm_apply (β i)).symm
    have hlabel (c L : ℝ) (n) (hn : n ∈ irModes c L) :
        packet7C3QuarticLabelSign c L n hn β = Equiv.Perm.sign σ • (1 : ℂ) := by
      unfold packet7C3QuarticLabelSign
      rw [hσ, ← Function.comp_assoc, (ExteriorAlgebra.ιMulti ℂ 4 (M := Gen (irDim c L))).map_perm]
      simp only [Units.smul_def, map_zsmul]
      change (Equiv.Perm.sign σ : ℤ) • packet7C3QuarticLabelSign c L n hn quarticOrderedLabels = _
      rw [quarticLabelSign_ordered]
    exact (hlabel c L n hn).trans (hlabel c' L' n' hn').symm
  · unfold packet7C3QuarticLabelSign
    rw [(ExteriorAlgebra.ιMulti ℂ 4).map_eq_zero_of_not_injective _ (fun hi =>
      hβ (Function.Injective.of_comp hi)),
      (ExteriorAlgebra.ιMulti ℂ 4).map_eq_zero_of_not_injective _ (fun hi =>
      hβ (Function.Injective.of_comp hi)), map_zero, map_zero]

end TiltedIsing.Impl.Reference
