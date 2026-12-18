-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareVacuumEstimate
import Mathlib.Tactic

/-! # The summed scalar of a physical mixed degree block -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The signed physical BBF block at fixed complete input degrees.
Its chart discrepancy is at the ordered slot `err`, and its marked
row is the absolute coefficient of the original insertion. -/
@[expose] noncomputable def witnessEndpointBareMixedDegreeBlock
    {T : RGTorusShape} {k d r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (f : Fin (r + 1) → ℕ) (root err : Fin (r + 1))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s : ℝ) (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (v : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d) : Algebra d :=
  let Γ := torusFirstStepModePeriodLattice T
  let site := Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)
  let idx := site ∘ finiteVolumeBBFSiteLeg Γ
  let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site.symm i) (site.symm j)
  let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
  let u (i : Fin (r + 1)) := if i = err then X - U else if i.val < err.val then X else U
  let mark (i : Fin (r + 1)) (z : Fin (f i + 2) → JetLeg × Q[Γ]) :=
    ∑ j : WitnessBareSiteWords k, if witnessBareSiteWord out j = List.ofFn z then
      witnessBareSiteCoefficient y rB rW out Y j else 0
  ∑ z : (i : Fin (r + 1)) → Fin (f i + 2) → JetLeg × Q[Γ],
    (∏ i, if i = root then mark i (z i) else
      ((f i + 2).factorial : ℂ)⁻¹ * finiteVolumeBBFPhysicalInput Γ τ κ ρ s
        (u i) (f i) (black ∘ z i) (fun j => (z i j).1) (fun j => (z i j).2)) •
    (let words := fun i => List.ofFn (z i)
     let lab := firstTreeInputSlotLabel words
     finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily words) (black ∘ lab)
       (idx ∘ lab) (idx ∘ lab) (v ∘ lab))

set_option backward.isDefEq.respectTransparency false in
/-- Summing the actual vacuum colour sectors restores the full absolute
marked-site mass and the ordinary chart degree masses. The common
majorant is the same branching count specialized to the empty outgoing
word (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareMixedDegreeBlock_scalar_le_of_quotientBounds
    {T : RGTorusShape} {k d r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (f : Fin (r + 1) → ℕ) (hf : ∀ i, Even (f i + 2))
    (root err : Fin (r + 1)) (pivot : Fin (f root + 2))
    (anchor : Q[torusFirstStepModePeriodLattice T])
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ ω z, ‖τ ω z‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (hcGram : 0 < cGram) (hΛ : 0 ≤ Λ)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (v : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[torusFirstStepModePeriodLattice T] → H) :
    let Γ := torusFirstStepModePeriodLattice T
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, (∑' z, ‖J (l, z) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s z) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
    (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    let site := Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)
    let idx := site ∘ finiteVolumeBBFSiteLeg Γ
    let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site.symm i) (site.symm j)
    let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
    let u (i : Fin (r + 1)) := if i = err then X - U else if i.val < err.val then X else U
    let mark (i : Fin (r + 1)) (z : Fin (f i + 2) → JetLeg × Q[Γ]) :=
      ∑ j : WitnessBareSiteWords k, if witnessBareSiteWord out j = List.ofFn z then
        witnessBareSiteCoefficient y rB rW out Y j else 0
    let P := witnessEndpointBareMixedDegreeBlock y rB rW out Y f root err τ g κ ρ s X U v
    let M := (ρ * Real.sqrt s) ^ (f root + 2) * ∑ z : Fin (f root + 2) → JetLeg × Q[Γ],
      ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (z j).2) *
        finiteVolumeJetBBFLineWeight Γ κ s (anchor - (z pivot).2)) * ‖mark root z‖
    ‖((r + 1).factorial : ℂ)⁻¹ * grassmannScalarPart d P‖ ≤
      (s ^ 2 / 4) * jetKernelOneStepCountedBranching (fun i => f i + 2)
        0 (Real.sqrt cGram / ρ) Λ *
        (M * ∏ i ∈ Finset.univ.erase root, finiteVolumeJetChartDegreeMass Γ (u i) (f i)) := by
  intro Γ J hline hgram hA hB site idx C black u mark P M
  let I := (i : Fin (r + 1)) → Fin (f i + 2) → JetLeg × Q[Γ]
  let Bc := (i : Fin (r + 1)) → Fin (f i + 2) → Bool
  let weight (z : I) := ∏ i, if i = root then mark i (z i) else
    ((f i + 2).factorial : ℂ)⁻¹ * finiteVolumeBBFPhysicalInput Γ τ κ ρ s
      (u i) (f i) (black ∘ z i) (fun j => (z i j).1) (fun j => (z i j).2)
  let E : JetKernelOneStepSelections (fun i => f i + 2) 0 := fun _ => ⟨∅, rfl⟩
  let role (b : Bc) :=
    jetKernelOneStepInputRole E (fun i j => jetKernelOneStepColorRepresentative (b i j))
  let V := {b : Bc // firstTreeRoleCount (role b) .fastWhite = firstTreeRoleCount (role b) .fastBlack}
  let a (b : V) : SourceRGVacuumColorDatum (r + 1) :=
    ⟨Nat.succ_pos r, f, 0, E, b.val, b.property, by
      change firstTreeRoleCount (role b.val) .external = 0
      rw [jetKernelOneStepInputRole_external_count]
      simp, hf⟩
  let slot := jetKernelOneStepInputEnum (fun i => f i + 2)
  let coord (z : I) j := z (slot.symm j).1 (slot.symm j).2
  let W (b : V) : ℂ := ∑ z : I,
    if (fun i j => black (z i j)) = b.val then
      weight z * grassmannScalarPart d (finiteVolumeBBFChoicePolynomial C
        (jetKernelOneStepInputFamily (fun i => f i + 2))
        (role b.val) b.property (idx ∘ coord z) (idx ∘ coord z) (v ∘ coord z))
    else 0
  have hscalar : grassmannScalarPart d P = ∑ b : V, W b :=
    witnessEndpoint_bareDegreeBlock_scalar_eq_vacuum f hf C idx v weight
  let c := (s ^ 2 / 4) * jetKernelOneStepCountedBranching (fun i => f i + 2)
    0 (Real.sqrt cGram / ρ) Λ
  let rootSector (b : Fin (f root + 2) → Bool) :=
    witnessEndpointBareRootSector Γ κ ρ s anchor b (mark root) pivot
  let Prow (i : Fin (r + 1)) (b : Fin (f i + 2) → Bool) : ℝ :=
    if h : i = root then rootSector (h ▸ b) else finiteVolumeJetChartColorMass Γ (u i) (f i) b
  have hroot (b : Fin (f root + 2) → Bool) : Prow root b = rootSector b := by simp [Prow]
  have hpoint (b : V) : ‖((r + 1).factorial : ℂ)⁻¹ * W b‖ ≤ c * ∏ i, Prow i (b.val i) := by
    let R (i : Fin (r + 1)) (z : Fin (f i + 2) → JetLeg × Q[Γ]) :=
      if i = root then mark i z else ((f i + 2).factorial : ℂ)⁻¹ *
        finiteVolumeBBFPhysicalInput Γ τ κ ρ s (u i) (f i) (b.val i)
          (fun j => (z j).1) (fun j => (z j).2)
    have hW : W b = ∑ z : I,
        if (fun i j => black (z i j)) = b.val then
          (∏ i, R i (z i)) * grassmannScalarPart d (finiteVolumeBBFChoicePolynomial C
            (jetKernelOneStepInputFamily (fun i => f i + 2))
            (role b.val) b.property (idx ∘ coord z) (idx ∘ coord z) (v ∘ coord z))
        else 0 := by
      unfold W
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : (fun i j => black (z i j)) = b.val
      · simp only [hz, ite_true, weight, R]
        congr 1
        exact Finset.prod_congr rfl fun i _ => by
          rw [show black ∘ z i = b.val i from congrFun hz i]
      · simp only [hz, ite_false]
    let pin (i : Fin (r + 1)) : Fin (f i + 2) :=
      if h : i = root then h.symm ▸ pivot else ⟨0, by omega⟩
    let p (i : Fin (r + 1)) := Fin.cast ((a b).length i).symm (pin i)
    have hp : Fin.cast ((a b).length root) (p root) = pivot := by simp [p, pin]
    have hprod : (∏ i, Prow i (b.val i)) =
        rootSector (b.val root) * ∏ i ∈ Finset.univ.erase root,
          finiteVolumeJetChartColorMass Γ (u i) (f i) (b.val i) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root), hroot]
      exact congrArg (rootSector (b.val root) * ·) (Finset.prod_congr rfl fun i hi =>
        dite_eq_right (Finset.ne_of_mem_erase hi))
    have he := witnessEndpoint_bareMixedVacuum_eq_unitContraction y rB rW out Y
      (a b) root err τ g κ ρ s cGram hρ hs hcGram X U v
    have hbound := witnessEndpoint_bareMixedVacuum_le_of_quotientBounds y rB rW out Y
      (a b) root err p anchor τ hτ g κ ρ s cGram Λ hκ hρ hs hcGram hΛ X U A B
      hline hgram hA hB
    rw [hprod, hW]
    rw [show (∑ z : I, if (fun i j => black (z i j)) = b.val then
      (∏ i, R i (z i)) * grassmannScalarPart d (finiteVolumeBBFChoicePolynomial C
        (jetKernelOneStepInputFamily (fun i => f i + 2))
        (role b.val) b.property (idx ∘ coord z) (idx ∘ coord z) (v ∘ coord z)) else 0) = _
      from he]
    simpa only [hp] using hbound
  let N (i : Fin (r + 1)) :=
    if i = root then M else finiteVolumeJetChartDegreeMass Γ (u i) (f i)
  have hnon (i : Fin (r + 1)) (b : Fin (f i + 2) → Bool) : 0 ≤ Prow i b := by
    unfold Prow
    split_ifs
    · unfold rootSector witnessEndpointBareRootSector
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => ?_)
      split_ifs
      · unfold finiteVolumeJetBBFPositionWeight finiteVolumeJetBBFLineWeight
        positivity
      · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hsum (i : Fin (r + 1)) : ∑ b : Fin (f i + 2) → Bool, Prow i b = N i := by
    by_cases hi : i = root
    · subst i
      simp only [hroot, N, ite_true, rootSector, witnessEndpointBareRootSector, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => by simp
    · simp only [N, Prow, dite_eq_right hi, ite_eq_right hi]
      exact finiteVolumeJetChartColorMass_sum Γ (u i) (f i)
  have hcol : (∑ b : V, ∏ i, Prow i (b.val i)) ≤ ∏ i, N i := by
    rw [← show (∑ b : Bc, ∏ i, Prow i (b i)) = ∏ i, N i by
      rw [← Fintype.prod_sum Prow]
      exact Finset.prod_congr rfl fun i _ => hsum i]
    exact Finset.sum_le_sum_of_injOn Subtype.val (fun _ _ _ _ h => Subtype.ext h)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => le_rfl)
      (fun b _ _ => Finset.prod_nonneg fun i _ => hnon i (b i))
  have hprod : (∏ i, N i) = M * ∏ i ∈ Finset.univ.erase root,
      finiteVolumeJetChartDegreeMass Γ (u i) (f i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
    simp only [N, ite_true]
    exact congrArg (M * ·) (Finset.prod_congr rfl fun i hi =>
      ite_eq_right (Finset.ne_of_mem_erase hi))
  have hc : 0 ≤ c := by
    unfold c jetKernelOneStepCountedBranching
    positivity
  rw [hscalar, Finset.mul_sum]
  calc
    _ ≤ ∑ b : V, ‖((r + 1).factorial : ℂ)⁻¹ * W b‖ := norm_sum_le _ _
    _ ≤ ∑ b : V, c * ∏ i, Prow i (b.val i) := Finset.sum_le_sum fun b _ => hpoint b
    _ = c * (∑ b : V, ∏ i, Prow i (b.val i)) := (Finset.mul_sum ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hcol hc).trans_eq (congrArg (c * ·) hprod)

end TiltedIsing.Impl.Transfer
