-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBarePhysicalDatum
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalEnumeration
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedChartCount
import Mathlib.Tactic

/-! # Retained selection and colour sums for the physical mixed endpoint -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Sum the physical half-scale masses over the retained subsets and
compatible colours at fixed complete input degrees. -/
@[expose] noncomputable def witnessEndpointBareMixedSelectionMass
    {T : RGTorusShape} {k r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (d : Fin (r + 1) → ℕ) (root err : Fin (r + 1))
    (anchor : Q[torusFirstStepModePeriodLattice T])
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram : ℝ) (ζ : ℂ)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)) : ℝ :=
  ∑ e : {e // e ∈ jetKernelOneStepRetainedBox d},
    ∑ S : JetKernelOneStepSelections (fun i => d i + 2) e.val,
      ∑ c : JetKernelOneStepColorFiber d e.val S,
        witnessEndpointBareMixedSelectedMass y rB rW out Y
          (jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d e.val S c)
          root err anchor τ g κ ρ s cGram ζ X U

theorem witnessEndpoint_bareMixedSelectionMass_nonneg
    {T : RGTorusShape} {k r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (d : Fin (r + 1) → ℕ) (root err : Fin (r + 1))
    (anchor : Q[torusFirstStepModePeriodLattice T])
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)) :
    0 ≤ witnessEndpointBareMixedSelectionMass y rB rW out Y d root err anchor τ g κ ρ s cGram ζ X U :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    witnessEndpoint_bareMixedSelectedMass_nonneg y rB rW out Y _ root err anchor τ g κ ρ s cGram hρ hs ζ X U

set_option backward.isDefEq.respectTransparency false in
/-- At fixed input degrees and placements of the marked and discrepancy
vertices, sum the half-scale norm of every nonconstant selected block
of the physical mixed shell. The complete colour partition uses the
absolute insertion row at its original position and ordinary relative
chart masses at all the other vertices (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareMixedSelectionMass_le_of_quotientBounds
    {T : RGTorusShape} {k r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (d : Fin (r + 1) → ℕ) (root err : Fin (r + 1))
    (pivot : Fin (d root + 2)) (anchor : Q[torusFirstStepModePeriodLattice T])
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ ω z, ‖τ ω z‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hGram : 0 < cGram) (hΛ : 0 ≤ Λ) (ζ : ℂ) (hζ : ζ ≠ 0)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[torusFirstStepModePeriodLattice T] → H) :
    let Γ := torusFirstStepModePeriodLattice T
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, (∑' z, ‖J (l, z) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s z) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
    (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    let u (i : Fin (r + 1)) := if i = err then X - U else if i.val < err.val then X else U
    let mark (z : Fin (d root + 2) → JetLeg × Q[Γ]) :=
      ∑ j : WitnessBareSiteWords k, if witnessBareSiteWord out j = List.ofFn z then
        witnessBareSiteCoefficient y rB rW out Y j else 0
    let R := (ρ * Real.sqrt s) ^ (d root + 2) * ∑ z : Fin (d root + 2) → JetLeg × Q[Γ],
      ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (z j).2) *
        finiteVolumeJetBBFLineWeight Γ κ s (anchor - (z pivot).2)) * ‖mark z‖
    let b := 1 / Real.sqrt (2 * ‖ζ‖)
    let t := Real.sqrt cGram / ρ
    witnessEndpointBareMixedSelectionMass y rB rW out Y d root err anchor τ g κ ρ s cGram ζ X U ≤
      jetKernelOneStepCountedBranching (fun i => d i + 2) b t Λ *
        (R * ∏ i ∈ Finset.univ.erase root, finiteVolumeJetChartDegreeMass Γ (u i) (d i)) := by
  intro Γ J hline hgram hA hB u mark R b t
  let F := jetKernelOneStepRetainedBox d
  let C (e : {e // e ∈ F}) (S : JetKernelOneStepSelections (fun i => d i + 2) e.val) :=
    JetKernelOneStepColorFiber d e.val S
  let M (i : Fin (r + 1)) :=
    if i = root then R else finiteVolumeJetChartDegreeMass Γ (u i) (d i)
  let rootSector (c : Fin (d root + 2) → Bool) :=
    witnessEndpointBareRootSector Γ κ ρ s anchor c mark pivot
  let P (i : Fin (r + 1)) (c : Fin (d i + 2) → Bool) : ℝ :=
    if h : i = root then rootSector (h ▸ c) else finiteVolumeJetChartColorMass Γ (u i) (d i) c
  have hroot (c : Fin (d root + 2) → Bool) : P root c = rootSector c := by simp [P]
  have hP (i : Fin (r + 1)) (c : Fin (d i + 2) → Bool) : 0 ≤ P i c := by
    unfold P
    split_ifs
    · unfold rootSector witnessEndpointBareRootSector
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => ?_)
      split_ifs
      · unfold finiteVolumeJetBBFPositionWeight finiteVolumeJetBBFLineWeight
        positivity
      · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> positivity
  have hsum (i : Fin (r + 1)) : ∑ c : Fin (d i + 2) → Bool, P i c = M i := by
    by_cases hi : i = root
    · subst i
      simp only [hroot, M, ite_true, rootSector, witnessEndpointBareRootSector, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => by simp
    · simp only [M, P, dite_eq_right hi, ite_eq_right hi]
      exact finiteVolumeJetChartColorMass_sum Γ (u i) (d i)
  have hM (i : Fin (r + 1)) : 0 ≤ M i := by
    rw [← hsum]
    exact Finset.sum_nonneg fun c _ => hP i c
  have hpartition (e : {e // e ∈ F}) (S : JetKernelOneStepSelections (fun i => d i + 2) e.val) :
      (∑ c : C e S, ∏ i, P i (c.val i)) ≤ ∏ i, M i := by
    rw [← show (∑ c : (i : Fin (r + 1)) → Fin (d i + 2) → Bool, ∏ i, P i (c i)) =
        ∏ i, M i by rw [← Fintype.prod_sum P]; exact Finset.prod_congr rfl fun i _ => hsum i]
    exact Finset.sum_le_sum_of_injOn Subtype.val
      (fun _ _ _ _ h => Subtype.ext h) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => le_rfl) (fun c _ _ => Finset.prod_nonneg fun i _ => hP i (c i))
  let L (e : {e // e ∈ F}) (S : JetKernelOneStepSelections (fun i => d i + 2) e.val)
      (c : C e S) :=
    witnessEndpointBareMixedSelectedMass y rB rW out Y
      (jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d e.val S c)
      root err anchor τ g κ ρ s cGram ζ X U
  have hL (e : {e // e ∈ F}) (S : JetKernelOneStepSelections (fun i => d i + 2) e.val) (c : C e S) :
      0 ≤ L e S c :=
    witnessEndpoint_bareMixedSelectedMass_nonneg y rB rW out Y _ root err anchor τ g
      κ ρ s cGram hρ hs ζ X U
  have hF : F ⊆ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1)) := by
    exact Finset.Subset.rfl
  have h : (∑ e, ∑ S, ∑ c, ‖L e S c‖) ≤
      1 * (jetKernelOneStepCountedBranching (fun i => d i + 2) b t Λ * ∏ i, M i) := by
    refine finiteVolumeBBF_selection_defect_sum_le_of_datum_bounds F hF hM C
      (fun e S c i => P i (c.val i)) hpartition 1 b t zero_le_one
      (by dsimp [b]; positivity) (by dsimp [t]; positivity) hΛ L ?_
    intro e S c
    let a := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d e.val S c
    let pin (i : Fin (r + 1)) : Fin (d i + 2) := if h : i = root then h.symm ▸ pivot else ⟨0, by omega⟩
    let p (i : Fin (r + 1)) := Fin.cast (a.length i).symm (pin i)
    have hp : Fin.cast (a.length root) (p root) = pivot := by simp [p, pin]
    have hbound := witnessEndpoint_bareMixedSelectedMass_le_of_quotientBounds y rB rW out Y
      a root err p anchor τ hτ g κ ρ s cGram Λ hκ hρ hs hGram hΛ ζ hζ X U A B hline hgram hA hB
    have hprod : (∏ i, P i (c.val i)) =
        rootSector (c.val root) * ∏ i ∈ Finset.univ.erase root,
          finiteVolumeJetChartColorMass Γ (u i) (d i) (c.val i) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root), hroot]
      exact congrArg (rootSector (c.val root) * ·) (Finset.prod_congr rfl fun i hi =>
        dite_eq_right (Finset.ne_of_mem_erase hi))
    rw [Real.norm_of_nonneg (hL e S c), one_mul, Nat.add_sub_cancel, hprod]
    change L e S c ≤ _ at hbound
    rw [hp] at hbound
    exact hbound
  have hprod : (∏ i, M i) = R * ∏ i ∈ Finset.univ.erase root,
      finiteVolumeJetChartDegreeMass Γ (u i) (d i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
    simp only [M, ite_true]
    exact congrArg (R * ·) (Finset.prod_congr rfl fun i hi =>
      ite_eq_right (Finset.ne_of_mem_erase hi))
  simp only [Real.norm_of_nonneg (hL _ _ _), one_mul, hprod] at h
  exact h

end TiltedIsing.Impl.Transfer
