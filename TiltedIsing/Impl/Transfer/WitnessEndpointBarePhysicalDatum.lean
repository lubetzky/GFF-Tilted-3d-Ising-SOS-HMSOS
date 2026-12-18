-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareAnchoredDatum
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedChartCount
import Mathlib.Tactic

/-! # The physical quotient pairing in the mixed endpoint estimate -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The pairing in the signed unit-coordinate expansion of the physical
mixed shell. BBF contracts a black slot against a white slot while keeping
the original jets, flavours and positions. -/
@[expose] noncomputable def witnessEndpointBareUnitPairing
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (s cGram : ℝ) (l m : JetLeg × Q[Γ]) : ℂ :=
  finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    ((jetBlackLabel (infraredLabelFlavor l.1.1), l.1.2), l.2)
    ((jetWhiteLabel (infraredLabelFlavor m.1.1), m.1.2), m.2)

/-- The weighted row of a single colour of the signed absolute endpoint.
The first pivot is taken in the original order of the marked word. -/
@[expose] noncomputable def witnessEndpointBareRootSector
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {f : ℕ}
    (κ ρ s : ℝ) (anchor : Q[Γ]) (b : Fin f → Bool)
    (marked : (Fin f → JetLeg × Q[Γ]) → ℂ) (pivot : Fin f) : ℝ :=
  (ρ * Real.sqrt s) ^ f *
    ∑ z : Fin f → JetLeg × Q[Γ], if (fun j => decide ((z j).1.1.val % 2 = 0)) = b then
      ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (z j).2) *
        finiteVolumeJetBBFLineWeight Γ κ s (anchor - (z pivot).2)) * ‖marked z‖
    else 0

/-- Absolute coefficient mass of the actual signed mixed selected block,
with the common half-scale field and factorial factors. This weighs its
original output word at the insertion site (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
@[expose] noncomputable def witnessEndpointBareMixedSelectedMass
    {T : RGTorusShape} {k r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (a : JetKernelOneStepColorDatum (r + 1)) (root err : Fin (r + 1))
    (anchor : Q[torusFirstStepModePeriodLattice T])
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram : ℝ) (ζ : ℂ)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)) : ℝ :=
  let Γ := torusFirstStepModePeriodLattice T
  let u (i : Fin (r + 1)) := if i = err then X - U else if i.val < err.val then X else U
  let M (i : Fin (r + 1)) : ℂ :=
    ((ρ ^ (a.degree i + 2) * (Real.sqrt s) ^ (a.degree i + 2) : ℝ) : ℂ)
  let mark (i : Fin (r + 1)) (z : Fin (a.degree i + 2) → JetLeg × Q[Γ]) :=
    ∑ j : WitnessBareSiteWords k, if witnessBareSiteWord out j = List.ofFn z then
      witnessBareSiteCoefficient y rB rW out Y j else 0
  let R (α : Fin (a.family.words root).length → JetLeg)
      (x : Fin (a.family.words root).length → Q[Γ]) :=
    if a.mask root α then M root * mark root
      (fun j => (α (Fin.cast (a.length root).symm j), x (Fin.cast (a.length root).symm j)))
    else 0
  let K (i : Fin (r + 1)) : (Fin (a.family.words i).length → JetLeg) →
      (Fin (a.family.words i).length → Q[Γ]) → ℂ :=
    if h : i = root then h.symm ▸ R else fun α x =>
      ((a.degree i + 2).factorial : ℂ)⁻¹ * a.quotientInput Γ τ κ s u i α x
  let F (α : Fin a.external → JetLeg) :=
    (∏ i, M i) * (((cGram * s : ℝ) : ℂ)⁻¹) ^ a.pairs * (s : ℂ) ^ jetWordOrder α
  let J := witnessEndpointBareUnitPairing Γ τ g s cGram
  ∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
    ((ρ ^ a.external * (s / 2) ^ ((a.external : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ (a.external / 2)‖ * ‖((r + 1).factorial : ℂ)⁻¹‖) *
      (s / 2) ^ jetWordOrder α) *
      finiteVolumeJetBBFPositionWeight Γ κ (s / 2) (Fin.cons anchor x) *
      ‖(F α)⁻¹ * jetKernelOneStepContraction a.family J K α x‖

theorem witnessEndpoint_bareMixedSelectedMass_nonneg
    {T : RGTorusShape} {k r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (a : JetKernelOneStepColorDatum (r + 1)) (root err : Fin (r + 1))
    (anchor : Q[torusFirstStepModePeriodLattice T])
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)) :
    0 ≤ witnessEndpointBareMixedSelectedMass y rB rW out Y a root err anchor τ g κ ρ s cGram ζ X U := by
  unfold witnessEndpointBareMixedSelectedMass
  refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun x _ => ?_
  unfold finiteVolumeJetBBFPositionWeight
  positivity

set_option backward.isDefEq.respectTransparency false in
/-- The signed physical selected block is bounded using the line and
Gram estimates on the original quotient shell. Colour reassignment
preserves translations and takes a subset of the original line rows.
The powers on the right are indexed by the actual retained degrees
and contracted complements (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareMixedSelectedMass_le_of_quotientBounds
    {T : RGTorusShape} {k r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (a : JetKernelOneStepColorDatum (r + 1)) (root err : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.family.words i).length)
    (anchor : Q[torusFirstStepModePeriodLattice T])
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
    let mark (z : Fin (a.degree root + 2) → JetLeg × Q[Γ]) :=
      ∑ j : WitnessBareSiteWords k, if witnessBareSiteWord out j = List.ofFn z then
        witnessBareSiteCoefficient y rB rW out Y j else 0
    let p := Fin.cast (a.length root) (pivot root)
    let M := witnessEndpointBareRootSector Γ κ ρ s anchor (a.color root) mark p
    let b := 1 / Real.sqrt (2 * ‖ζ‖)
    let t := Real.sqrt cGram / ρ
    witnessEndpointBareMixedSelectedMass y rB rW out Y a root err anchor τ g κ ρ s cGram ζ X U ≤
      (4 * Λ ^ r / ((r + 1).factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => a.degree i + 2 - a.retained i)) : ℝ) *
        (∏ i, b ^ (a.retained i) * t ^ (a.degree i + 2 - a.retained i)) *
        (M * ∏ i ∈ Finset.univ.erase root,
          finiteVolumeJetChartColorMass Γ (u i) (a.degree i) (a.color i)) := by
  intro Γ J hline hgram hA hB u mark p M b t
  let black (l : JetLeg) : JetLeg := (jetBlackLabel (infraredLabelFlavor l.1), l.2)
  let white (l : JetLeg) : JetLeg := (jetWhiteLabel (infraredLabelFlavor l.1), l.2)
  let J' := witnessEndpointBareUnitPairing Γ τ g s cGram
  have htrans (z : Q[Γ]) (l m : JetLeg × Q[Γ]) :
      J' (l.1, l.2 + z) (m.1, m.2 + z) = J' l m := by
    simp only [J', witnessEndpointBareUnitPairing, finiteVolumeJetBBFUnitPairing,
      add_sub_add_right_eq_sub]
  obtain ⟨_, h⟩ := witnessEndpoint_bareMixedAnchoredDatum_le y rB rW out Y a root err pivot anchor
    τ hτ κ ρ s Λ hκ hρ hs hΛ X U J' htrans (fun l m => hline (black l) (white m))
    (fun l => A (black l.1, l.2)) (fun m => B (white m.1, m.2))
    (fun l m => hgram (black l.1, l.2) (white m.1, m.2))
    (fun l => hA _) (fun m => hB _)
  have h := h cGram hGram ζ hζ
  have hcap := funext a.capacity
  rw [hcap, mul_assoc (4 / ((r + 1).factorial : ℝ)), a.fieldCosts_eq b t] at h
  have hM : ‖((ρ ^ (a.degree root + 2) * (Real.sqrt s) ^ (a.degree root + 2) : ℝ) : ℂ)‖ =
      (ρ * Real.sqrt s) ^ (a.degree root + 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
  rw [hM] at h
  have hfactor (x y z : ℝ) :
      4 / ((r + 1).factorial : ℝ) * x * (y * (z * Λ ^ r)) =
        (4 * Λ ^ r / ((r + 1).factorial : ℝ)) * y * x * z := by ring
  change witnessEndpointBareMixedSelectedMass y rB rW out Y a root err anchor τ g κ ρ s cGram ζ X U ≤
    (4 / ((r + 1).factorial : ℝ) *
        ∏ i, b ^ (a.retained i) * t ^ (a.degree i + 2 - a.retained i)) *
      ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i => a.degree i + 2 - a.retained i)) : ℝ) *
        ((M * ∏ i ∈ Finset.univ.erase root,
          finiteVolumeJetChartColorMass Γ (u i) (a.degree i) (a.color i)) * Λ ^ r)) at h
  exact h.trans_eq (hfactor _ _ _)

end TiltedIsing.Impl.Transfer
