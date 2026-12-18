-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareVacuumDegree
public import TiltedIsing.Impl.Transfer.WitnessEndpointBarePhysicalSelection
import Mathlib.Tactic

/-! # Actual nonconstant output coordinates of the mixed bare shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The nonconstant part of the same signed physical degree block used
for the vacuum estimate is the sum of the actual unit contractions with
their retained derivative factors restored. The outgoing generators
may include the physical active projection (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareMixedDegreeBlock_sub_scalar_eq_unitContractions
    {T : RGTorusShape} {k d r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (f : Fin (r + 1) → ℕ) (hf : ∀ i, Even (f i + 2)) (root err : Fin (r + 1))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hGram : 0 < cGram)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (v : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d) :
    let Γ := torusFirstStepModePeriodLattice T
    let u (i : Fin (r + 1)) := if i = err then X - U else if i.val < err.val then X else U
    let P := witnessEndpointBareMixedDegreeBlock y rB rW out Y f root err τ g κ ρ s X U v
    let J := witnessEndpointBareUnitPairing Γ τ g s cGram
    let M (i : Fin (r + 1)) : ℂ :=
      ((ρ ^ (f i + 2) * (Real.sqrt s) ^ (f i + 2) : ℝ) : ℂ)
    P - grassmannScalarPart d P • 1 =
      ∑ e : {e // e ∈ jetKernelOneStepRetainedBox f},
        ∑ S : JetKernelOneStepSelections (fun i => f i + 2) e.val,
          ∑ b : JetKernelOneStepColorFiber f e.val S,
            let a := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) f e.val S b
            let K (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
                (x : Fin (a.family.words i).length → Q[Γ]) :=
              if i = root then
                if a.mask i α then M i *
                  ∑ j : WitnessBareSiteWords k, if witnessBareSiteWord out j = List.ofFn
                    (fun j => (α (Fin.cast (a.length i).symm j), x (Fin.cast (a.length i).symm j))) then
                      witnessBareSiteCoefficient y rB rW out Y j else 0
                else 0
              else ((f i + 2).factorial : ℂ)⁻¹ * a.quotientInput Γ τ κ s u i α x
            ∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
              (((∏ i, M i) * (((cGram * s : ℝ) : ℂ)⁻¹) ^ a.pairs *
                  ∏ j, (s : ℂ) ^ (α j).2.order)⁻¹ *
                jetKernelOneStepContraction a.family J K α x) •
                ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j, x j)) := by
  intro Γ u P J M
  let site := Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)
  let idx := site ∘ finiteVolumeBBFSiteLeg Γ
  let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site.symm i) (site.symm j)
  let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
  let I := (i : Fin (r + 1)) → Fin (f i + 2) → JetLeg × Q[Γ]
  let mark (i : Fin (r + 1)) (z : Fin (f i + 2) → JetLeg × Q[Γ]) :=
    ∑ j : WitnessBareSiteWords k, if witnessBareSiteWord out j = List.ofFn z then
      witnessBareSiteCoefficient y rB rW out Y j else 0
  let weight (z : I) := ∏ i, if i = root then mark i (z i) else
    ((f i + 2).factorial : ℂ)⁻¹ * finiteVolumeBBFPhysicalInput Γ τ κ ρ s
      (u i) (f i) (black ∘ z i) (fun j => (z i j).1) (fun j => (z i j).2)
  have hp := witnessEndpoint_bareDegreeBlock_sub_scalar_eq_colorFiber f hf C idx v weight
  dsimp only at hp
  rw [show P - grassmannScalarPart d P • 1 = _ from hp]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun S _ =>
    Finset.sum_congr rfl fun b _ => ?_
  let a := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) f e.val S b
  let slot := jetKernelOneStepInputEnum (fun i => f i + 2)
  let coord (z : I) j := z (slot.symm j).1 (slot.symm j).2
  let role := jetKernelOneStepInputRole S
    (fun i j => jetKernelOneStepColorRepresentative (b.val i j))
  let R (i : Fin (r + 1)) (z : Fin (f i + 2) → JetLeg × Q[Γ]) :=
    if i = root then mark i z else ((f i + 2).factorial : ℂ)⁻¹ *
      finiteVolumeBBFPhysicalInput Γ τ κ ρ s (u i) (f i) (b.val i)
        (fun j => (z j).1) (fun j => (z j).2)
  calc
    _ = ∑ z : I, if (fun i j => black (z i j)) = b.val then
          (∏ i, R i (z i)) • finiteVolumeBBFChoicePolynomial C
            (jetKernelOneStepInputFamily (fun i => f i + 2))
            role b.property.1 (idx ∘ coord z) (idx ∘ coord z) (v ∘ coord z)
        else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      let Q := finiteVolumeBBFChoicePolynomial C
        (jetKernelOneStepInputFamily (fun i => f i + 2)) role b.property.1
        (idx ∘ coord z) (idx ∘ coord z) (v ∘ coord z)
      let sameColor := (fun i j => black (z i j)) = b.val
      change (if sameColor then weight z • Q else 0) =
        (if sameColor then (∏ i, R i (z i)) • Q else 0)
      by_cases hz : sameColor
      · rw [ite_eq_left hz, ite_eq_left hz]
        apply congrArg (fun c : ℂ => c • Q)
        exact Finset.prod_congr rfl fun i _ => by
          simp only [R, show black ∘ z i = b.val i from congrFun hz i]
      · rw [ite_eq_right hz, ite_eq_right hz]
    _ = _ := witnessEndpoint_bareMixedSelectedBlock_eq_unitContraction y rB rW out Y
      a root err τ g κ ρ s cGram hρ hs hGram X U v

end TiltedIsing.Impl.Transfer
