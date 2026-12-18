-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareUnitContraction
public import TiltedIsing.Impl.Transfer.WitnessEndpointBareSignedBBF
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartDatum
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFInputTransport
import Mathlib.Tactic

/-! # Original endpoint and chart rows in the signed unit contraction -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The actual insertion uses zero jets in every slot. The jet part
of the unit-coordinate transport therefore leaves its grouped signed
row unchanged (Lemma 5.47 [`lem:one-insertion-rg`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareRoot_jetScale
    {T : RGTorusShape} {n f : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra n)
    (z : Fin f → JetLeg × Q[torusFirstStepModePeriodLattice T]) (s : ℝ) :
    let K := ∑ i : WitnessBareSiteWords n, if witnessBareSiteWord out i = List.ofFn z then
      witnessBareSiteCoefficient y rB rW out Y i else 0
    (∏ j, (s : ℂ) ^ (z j).1.2.order) * K = K := by
  intro K
  dsimp only [K]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : witnessBareSiteWord out i = List.ofFn z
  · have hj (j : Fin f) : (z j).1.2 = JetMultiIndex.zero := by
      have hm : z j ∈ witnessBareSiteWord out i := by
        rw [h, List.mem_ofFn]
        exact ⟨j, rfl⟩
      unfold witnessBareSiteWord at hm
      split_ifs at hm
      · obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
        exact (congrArg (fun l => l.1.2) hk).symm
      · simp at hm
    rw [ite_eq_left h]
    simp [hj, JetMultiIndex.order, JetMultiIndex.zero]
  · rw [ite_eq_right h, mul_zero]

/-- Each ordinary physical row of the selected contraction, with its
original factorial, is exactly the corresponding unit colour slice.
This applies to the discrepancy chart as well as either ordinary bulk
chart (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareOrdinary_unitRow
    {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1)) (i : Fin (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (u : Fin (r + 1) → FiniteVolumeJetChart Γ)
    (α : Fin (a.family.words i).length → JetLeg) (x : Fin (a.family.words i).length → Q[Γ]) :
    let M := ((ρ ^ (a.degree i + 2) * (Real.sqrt s) ^ (a.degree i + 2) : ℝ) : ℂ)
    let e := Fin.cast (a.length i).symm
    M * ((∏ j, (s : ℂ) ^ (α j).2.order) *
      (((a.degree i + 2).factorial : ℂ)⁻¹ *
        finiteVolumeBBFPhysicalInput Γ τ κ ρ s (u i) (a.degree i) (a.color i) (α ∘ e) (x ∘ e))) =
      ((a.degree i + 2).factorial : ℂ)⁻¹ * a.quotientInput Γ τ κ s u i α x := by
  intro M e
  have hprod : (∏ j, (s : ℂ) ^ (α j).2.order) = (s : ℂ) ^ jetWordOrder (α ∘ e) := by
    rw [jetWordOrder, ← Finset.prod_pow_eq_pow_sum]
    exact (Equiv.prod_comp (finCongr (a.length i).symm)
      (fun j => (s : ℂ) ^ (α j).2.order)).symm
  rw [hprod, JetKernelOneStepColorDatum.quotientInput,
    finiteVolumeBBFRescaledInput_eq_scaled_physical Γ τ κ ρ s hρ hs (u i)
      (a.degree i) (a.even i)]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The actual signed mixed bare block, with a marked root and a distinct
ordinary discrepancy, is a unit Gram contraction of the original
absolute and relative rows. This is an equality before taking absolute
values or summing the retained selections (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareMixedSelectedBlock_eq_unitContraction
    {T : RGTorusShape} {k d r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (a : JetKernelOneStepColorDatum (r + 1)) (root err : Fin (r + 1))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (v : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d) :
    let Γ := torusFirstStepModePeriodLattice T
    let site := Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)
    let idx := site ∘ finiteVolumeBBFSiteLeg Γ
    let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site.symm i) (site.symm j)
    let D := (i : Fin (r + 1)) → Fin (a.degree i + 2) → JetLeg × Q[Γ]
    let slot := jetKernelOneStepInputEnum (fun i => a.degree i + 2)
    let coord (z : D) j := z (slot.symm j).1 (slot.symm j).2
    let role := jetKernelOneStepInputRole a.selection
      (fun i j => jetKernelOneStepColorRepresentative (a.color i j))
    let t (l : JetLeg) := (s : ℂ) ^ l.2.order
    let c : ℂ := ((cΓ * s : ℝ) : ℂ)
    let M (i : Fin (r + 1)) : ℂ :=
      ((ρ ^ (a.degree i + 2) * (Real.sqrt s) ^ (a.degree i + 2) : ℝ) : ℂ)
    let J (l m : JetLeg × Q[Γ]) :=
      finiteVolumeJetBBFUnitPairing Γ τ g s (cΓ * s)
        ((jetBlackLabel (infraredLabelFlavor l.1.1), l.1.2), l.2)
        ((jetWhiteLabel (infraredLabelFlavor m.1.1), m.1.2), m.2)
    let u (i : Fin (r + 1)) := if i = err then X - U else if i.val < err.val then X else U
    let mark (i : Fin (r + 1)) (z : Fin (a.degree i + 2) → JetLeg × Q[Γ]) :=
      ∑ j : WitnessBareSiteWords k, if witnessBareSiteWord out j = List.ofFn z then
        witnessBareSiteCoefficient y rB rW out Y j else 0
    let R (i : Fin (r + 1)) (z : Fin (a.degree i + 2) → JetLeg × Q[Γ]) :=
      if i = root then mark i z else
        ((a.degree i + 2).factorial : ℂ)⁻¹ * finiteVolumeBBFPhysicalInput Γ τ κ ρ s
          (u i) (a.degree i) (a.color i) (fun j => (z j).1) (fun j => (z j).2)
    let K (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
        (x : Fin (a.family.words i).length → Q[Γ]) :=
      if i = root then
        if a.mask i α then M i * mark i
          (fun j => (α (Fin.cast (a.length i).symm j), x (Fin.cast (a.length i).symm j)))
        else 0
      else ((a.degree i + 2).factorial : ℂ)⁻¹ * a.quotientInput Γ τ κ s u i α x
    (∑ z : D, if (fun i j => decide ((z i j).1.1.val % 2 = 0)) = a.color then
      (∏ i, R i (z i)) •
        finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => a.degree i + 2))
          role a.balanced (idx ∘ coord z) (idx ∘ coord z) (v ∘ coord z)
      else 0) =
      ∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
        (((∏ i, M i) * c⁻¹ ^ a.pairs * ∏ j, t (α j))⁻¹ *
          jetKernelOneStepContraction a.family J K α x) •
          ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j, x j)) := by
  intro Γ site idx C D slot coord role t c M J u mark R K
  have hJ (l m : JetLeg × Q[Γ]) :
      c⁻¹ * ((t l.1)⁻¹ * (t m.1)⁻¹ * C (idx l) (idx m)) = J l m := by
    simpa only [C, idx, Function.comp_apply, Matrix.of_apply, Equiv.symm_apply_apply] using
      witnessEndpoint_bareGridPairing_unit Γ τ g s cΓ hs hcΓ l m
  have hK (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
      (x : Fin (a.family.words i).length → Q[Γ]) :
      (if a.mask i α then M i * ((∏ j, t (α j)) *
        R i (fun j => (α (Fin.cast (a.length i).symm j), x (Fin.cast (a.length i).symm j))))
      else 0) = K i α x := by
    let e := finCongr (a.length i).symm
    let z : Fin (a.degree i + 2) → JetLeg × Q[Γ] := fun j => (α (e j), x (e j))
    by_cases hi : i = root
    · simp only [K, R, ite_eq_left hi]
      split_ifs with h
      · have hprod : (∏ j, t (α j)) = ∏ j, (s : ℂ) ^ (z j).1.2.order :=
          (Equiv.prod_comp e (fun j => t (α j))).symm
        rw [hprod]
        exact congrArg (M i * ·) (witnessEndpoint_bareRoot_jetScale y rB rW out Y z s)
      · rfl
    · simp only [K, R, ite_eq_right hi]
      split_ifs with h
      · exact witnessEndpoint_bareOrdinary_unitRow a i Γ τ κ ρ s hρ hs u α x
      · simp only [JetKernelOneStepColorDatum.quotientInput, finiteVolumeBBFRescaledInput]
        have hm : ¬ jetKernelOneStepWordColorMask (a.color i)
            (α ∘ Fin.cast (a.length i).symm) := by
          intro hm
          apply h
          have hh := (a.mask_original i (α ∘ Fin.cast (a.length i).symm)).mpr hm
          simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using hh
        rw [ite_eq_right hm, mul_zero]
  rw [witnessEndpoint_bareSelectedBlock_eq_unitContraction a C idx v R ρ s cΓ hρ hs hcΓ]
  rw [show (fun l m => c⁻¹ * ((t l.1)⁻¹ * (t m.1)⁻¹ * C (idx l) (idx m))) = J
    from funext fun l => funext (hJ l)]
  have hKernel :
      (fun (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
        (x : Fin (a.family.words i).length → Q[Γ]) =>
        if a.mask i α then M i * ((∏ j, t (α j)) *
          R i (fun j => (α (Fin.cast (a.length i).symm j), x (Fin.cast (a.length i).symm j))))
        else 0) = K := funext fun i => funext fun α => funext (hK i α)
  dsimp only [M, t] at hKernel
  rw [hKernel]

end TiltedIsing.Impl.Transfer
