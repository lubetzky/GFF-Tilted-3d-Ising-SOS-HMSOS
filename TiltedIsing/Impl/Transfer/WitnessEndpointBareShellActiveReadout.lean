-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareShellRetainedReadout
public import TiltedIsing.Impl.Transfer.WitnessEndpointBareShellPhysicalCoefficient
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import Mathlib.Tactic

/-! # Linear readout of the signed nonconstant winding contribution -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The planar selected contraction lifted to the torus of the bare shell,
with the same outgoing field normalization as the physical degree block
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
@[expose] noncomputable def witnessEndpointBareShellLiftedCoefficient
    {T : RGTorusShape} {p : Fin 2 → ℝ × ℝ} {r : ℕ}
    (a : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.family.words i).length)
    (θ : AddChar (ℤ × ℤ) ℂ)
    (ρ s cGram : ℝ) (x₀ : HexCoord)
    (bulk : Fin (r + 1) → JetKernel p)
    (marked : (Fin (a.family.words root).length → JetLeg) →
      (Fin (a.family.words root).length → ℤ × ℤ) → ℂ)
    (G₀ : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (α : Fin a.external → JetLeg) (x : Fin a.external → Q[torusFirstStepModePeriodLattice T]) : ℂ :=
  let markScale := ρ ^ (a.degree root + 2) * (Real.sqrt s) ^ (a.degree root + 2)
  let F := (∏ i, ((ρ ^ (a.degree i + 2) * (Real.sqrt s) ^ (a.degree i + 2) : ℝ) : ℂ)) *
      (((cGram * s : ℝ) : ℂ)⁻¹) ^ a.pairs * (s : ℂ) ^ jetWordOrder α
  F⁻¹ * ((markScale : ℂ) *
    witnessEndpointBareShellLiftedContraction (T := T) a root pivot θ ρ s x₀ bulk marked G₀ α x)

set_option backward.isDefEq.respectTransparency false in
/-- The planar nonconstant degree block periodized into the active
Fourier fields of the bare torus shell (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
@[expose] noncomputable def witnessEndpointBareShellActiveLift
    {T : RGTorusShape} {p : Fin 2 → ℝ × ℝ} {d r : ℕ}
    (f : Fin (r + 1) → ℕ) (root : Fin (r + 1))
    (θ : AddChar (ℤ × ℤ) ℂ) (ρ s cGram : ℝ)
    (x₀ : HexCoord) (bulk : Fin (r + 1) → JetKernel p)
    (marked : (a : JetKernelOneStepColorDatum (r + 1)) →
      (Fin (a.family.words root).length → JetLeg) →
      (Fin (a.family.words root).length → ℤ × ℤ) → ℂ)
    (G₀ : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (active : Finset (Fin d))
    (v : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d) : Algebra d :=
  let Γ := torusFirstStepModePeriodLattice T
  let R := finiteVolumeActiveModeProjection active
  ∑ e : {e // e ∈ jetKernelOneStepRetainedBox f},
    ∑ S : JetKernelOneStepSelections (fun i => f i + 2) e.val,
      ∑ b : JetKernelOneStepColorFiber f e.val S,
        let a := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) f e.val S b
        let pivot (i : Fin (r + 1)) : Fin (a.family.words i).length :=
          ⟨0, by rw [a.length]; omega⟩
        ∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
          witnessEndpointBareShellLiftedCoefficient (T := T) a root pivot θ ρ s cGram
            x₀ bulk (marked a) G₀ α x •
            ExteriorAlgebra.ιMulti ℂ a.external (fun j => R (v (α j, x j)))

set_option backward.isDefEq.respectTransparency false in
/-- The active projection of the actual periodized-input nonconstant
degree block differs from the projected planar lift by precisely the
signed winding polynomial (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareShell_activeDegreeBlock_sub_lifted_eq
    {T : RGTorusShape} {p : Fin 2 → ℝ × ℝ} {k d r : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (f : Fin (r + 1) → ℕ) (hf : ∀ i, Even (f i + 2)) (root : Fin (r + 1))
    (θ : AddChar (ℤ × ℤ) ℂ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hGram : 0 < cGram)
    (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (x₀ : HexCoord) (bulk : Fin (r + 1) → JetKernel p)
    (marked : (a : JetKernelOneStepColorDatum (r + 1)) →
      (Fin (a.family.words root).length → JetLeg) →
      (Fin (a.family.words root).length → ℤ × ℤ) → ℂ)
    (G₀ : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (active : Finset (Fin d))
    (v : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d) :
    let Γ := torusFirstStepModePeriodLattice T
    let R := finiteVolumeActiveModeProjection active
    let P := witnessEndpointBareMixedDegreeBlock y (1 / Real.sqrt cut.cutoff.d.1)
      (Real.sqrt cut.cutoff.d.1) out Y f root (Fin.last r) τ g κ ρ s U 0 v
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    let L := witnessEndpointBareShellActiveLift f root θ ρ s cGram x₀ bulk marked G₀ active v
    ExteriorAlgebra.map R (P - grassmannScalarPart d P • 1) - L =
      ∑ e : {e // e ∈ jetKernelOneStepRetainedBox f},
        ∑ S : JetKernelOneStepSelections (fun i => f i + 2) e.val,
          ∑ b : JetKernelOneStepColorFiber f e.val S,
            let a := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) f e.val S b
            let pivot (i : Fin (r + 1)) : Fin (a.family.words i).length :=
              ⟨0, by rw [a.length]; omega⟩
            ∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
              witnessEndpointBareShellDifferenceCoefficient a root pivot θ τ κ ρ s cGram y cut
                out Y x₀ bulk (fun _ => U) (marked a) G₀ J α x •
                ExteriorAlgebra.ιMulti ℂ a.external (fun j => R (v (α j, x j))) := by
  intro Γ R P J L
  have hP := witnessEndpoint_bareShell_periodizedDegreeBlock_eq_scaledContractions y
    (1 / Real.sqrt cut.cutoff.d.1) (Real.sqrt cut.cutoff.d.1) out Y f hf root τ g
    κ ρ s cGram hρ hs hGram U v
  dsimp only at hP ⊢
  unfold L witnessEndpointBareShellActiveLift
  rw [hP]
  simp only [map_sum, map_smul, ExteriorAlgebra.map_apply_ιMulti,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun S _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun x _ => ?_
  let word := ExteriorAlgebra.ιMulti ℂ _ (fun j => R (v (α j, x j)))
  change (_ : ℂ) • word - _ • word = _ • word
  rw [← sub_smul]
  apply congrArg (fun z : ℂ => z • word)
  unfold witnessEndpointBareShellDifferenceCoefficient witnessEndpointBareShellLiftedCoefficient
  dsimp only
  rw [show (∏ j, (s : ℂ) ^ (α j).2.order) = (s : ℂ) ^ jetWordOrder α by
    simp only [jetWordOrder, Finset.prod_pow_eq_pow_sum], mul_sub, mul_sub]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The signed winding mass bounds the linear readout of the actual
active-projected nonconstant degree block relative to its planar lift,
including the order factorial (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareShell_activeDegreeBlock_readout_le_of_wordBound
    {T : RGTorusShape} {p : Fin 2 → ℝ × ℝ} {k d r : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (f : Fin (r + 1) → ℕ) (hf : ∀ i, Even (f i + 2)) (root : Fin (r + 1))
    (θ : AddChar (ℤ × ℤ) ℂ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hGram : 0 < cGram)
    (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (x₀ : HexCoord) (bulk : Fin (r + 1) → JetKernel p)
    (marked : (a : JetKernelOneStepColorDatum (r + 1)) →
      (Fin (a.family.words root).length → JetLeg) →
      (Fin (a.family.words root).length → ℤ × ℤ) → ℂ)
    (G₀ : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (active : Finset (Fin d))
    (v : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d)
    (ζ : ℂ) (read : Algebra d →ₗ[ℂ] ℂ) (B : ℝ) :
    let Γ := torusFirstStepModePeriodLattice T
    let R := finiteVolumeActiveModeProjection active
    let P := witnessEndpointBareMixedDegreeBlock y (1 / Real.sqrt cut.cutoff.d.1)
      (Real.sqrt cut.cutoff.d.1) out Y f root (Fin.last r) τ g κ ρ s U 0 v
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    let L := witnessEndpointBareShellActiveLift f root θ ρ s cGram x₀ bulk marked G₀ active v
    (∀ (m : ℕ) (α : Fin m → JetLeg) (x : Fin m → Q[Γ]),
      ‖read (ExteriorAlgebra.ιMulti ℂ m (fun j => R (v (α j, x j))))‖ ≤
        B * witnessEndpointBareOutputWeight
          ((-torusFirstStepModeCoordinates x₀ : HexCoord) : Q[Γ]) κ ρ s ζ α x) →
    ‖((r + 1).factorial : ℂ)⁻¹ *
      read (ExteriorAlgebra.map R (P - grassmannScalarPart d P • 1) - L)‖ ≤
      B * ∑ e : {e // e ∈ jetKernelOneStepRetainedBox f},
        ∑ S : JetKernelOneStepSelections (fun i => f i + 2) e.val,
          ∑ b : JetKernelOneStepColorFiber f e.val S,
            let a := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) f e.val S b
            let pivot (i : Fin (r + 1)) : Fin (a.family.words i).length :=
              ⟨0, by rw [a.length]; omega⟩
            witnessEndpointBareShellRetainedMass a root pivot θ τ κ ρ s cGram ζ y cut
              out Y x₀ bulk (fun _ => U) (marked a) G₀ J := by
  intro Γ R P J L hread
  rw [show ExteriorAlgebra.map R (P - grassmannScalarPart d P • 1) - L = _ from
    witnessEndpoint_bareShell_activeDegreeBlock_sub_lifted_eq y cut out Y f hf root θ τ g κ ρ s cGram
      hρ hs hGram U x₀ bulk marked G₀ active v]
  simp only [map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  let a := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) f e.val S b
  let pivot (i : Fin (r + 1)) : Fin (a.family.words i).length :=
    ⟨0, by rw [a.length]; omega⟩
  simpa only [map_sum, Finset.mul_sum, Function.comp_def, R, J, a, pivot] using
    witnessEndpoint_bareShell_retainedReadout_le_of_wordBound a root pivot θ τ κ ρ s cGram ζ
      y cut out Y x₀ bulk (fun _ => U) (marked a) G₀ J (R ∘ v) read B (hread a.external)

end TiltedIsing.Impl.Transfer
