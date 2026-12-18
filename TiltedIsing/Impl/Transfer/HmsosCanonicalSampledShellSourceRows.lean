-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedEndpoints
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellPinnedLift
import Mathlib.Tactic

/-! # Lifted endpoint rows for the sampled source increment -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Classical

/-- The scaled, gauged endpoint row on a complete occurrence word, with
the value of the raw sampled source kernel taken at its absolute positions.
The weight and color mask are those of the ordinary endpoint
(§5.5.1 [`sec:bulk-sources`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledShell_sourceEndpoint {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (V : Fin r → SourceRGRawKernel)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (ρ s : ℝ)
    (i : Fin r) (α : Fin (d.family.words i).length → JetLeg)
    (x : Fin (d.family.words i).length → ℤ × ℤ) : ℂ :=
  let e := finCongr (d.length i)
  let χ := fun a : JetLeg => if a.1.val % 2 = 0 then
    (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
  let weight : ℂ := ((ρ ^ (d.family.words i).length *
    (Real.sqrt s) ^ (d.family.words i).length : ℝ) : ℂ) *
      ∏ j, (s : ℂ) ^ (α j).2.order
  weight * (if jetKernelOneStepWordColorMask (d.color i) (α ∘ e.symm) then
    V i (d.degree i + 2) (α ∘ e.symm) (x ∘ e.symm) *
      ∏ j, χ (α j) (x j) else 0)

/-- On a source-free input, the gauged row is exactly the endpoint, with its original phase and engineering weights. -/
theorem hmsosSampledShell_sourceEndpoint_eq_liftedInput
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (V : Fin r → JetKernel p) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (ρ s : ℝ)
    (i : Fin r) (α : Fin (d.family.words i).length → JetLeg)
    (x : Fin (d.family.words i).length → ℤ × ℤ) :
    hmsosSampledShell_sourceEndpoint d (fun i => (V i).value) τ ρ s i α x =
      d.liftedInput V τ ρ s i α x := rfl

/-- The same endpoint weight acts on each summand of a sourced input.
Thus the source insertion leaves the normalization of its connected
history unchanged. -/
theorem hmsosSampledShell_sourceEndpoint_add
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (V U : Fin r → SourceRGRawKernel)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (ρ s : ℝ)
    (i : Fin r) (α : Fin (d.family.words i).length → JetLeg)
    (x : Fin (d.family.words i).length → ℤ × ℤ) :
    hmsosSampledShell_sourceEndpoint d (fun i => sourceRGRawAdd (V i) (U i)) τ ρ s i α x =
      hmsosSampledShell_sourceEndpoint d V τ ρ s i α x +
        hmsosSampledShell_sourceEndpoint d U τ ρ s i α x := by
  simp only [hmsosSampledShell_sourceEndpoint, sourceRGRawAdd]
  split <;> ring

/-- At fixed source and flavor labels, an all-position absolute mass
gives the summable envelope for the actual gauged row on each admissible
relative-coordinate fibre. The sum over shifts is performed in the
majorant and the signed row uses its own lifted argument. -/
theorem hmsosSampledShell_sourceEndpointEnvelope_of_absolutePositions
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (V : Fin r → SourceRGRawKernel)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1) (ρ s : ℝ)
    (i : Fin r) (α : Fin (d.family.words i).length → JetLeg)
    {Y : Type*} (pivot : Fin (d.family.words i).length)
    (relative : Y → Fin (d.family.words i).length → ℤ × ℤ)
    (hinj : Function.Injective relative) (hpivot : ∀ y, relative y pivot = 0)
    (hV : Summable (fun x => ‖V i (d.degree i + 2) (α ∘ (finCongr (d.length i)).symm)
      (x ∘ (finCongr (d.length i)).symm)‖)) :
    ∃ M : Y → ℝ, Summable M ∧
      ∀ y shift, ‖hmsosSampledShell_sourceEndpoint d V τ ρ s i α
        (fun j => relative y j + shift)‖ ≤ M y := by
  let J := Fin (d.family.words i).length
  let e := finCongr (d.length i)
  let K (x : J → ℤ × ℤ) := V i (d.degree i + 2) (α ∘ e.symm) (x ∘ e.symm)
  let c : ℂ := ((ρ ^ (d.family.words i).length *
    (Real.sqrt s) ^ (d.family.words i).length : ℝ) : ℂ) *
      ∏ j, (s : ℂ) ^ (α j).2.order
  let M (y : Y) := ∑' shift, ‖K (fun j => relative y j + shift)‖
  obtain ⟨hM, _, hrow⟩ := hmsosSampledShell_liftEnvelope_of_absolutePositions pivot
    relative hinj hpivot K hV
  refine ⟨fun y => ‖c‖ * M y, hM.mul_left _, ?_⟩
  intro y shift
  apply (show ‖hmsosSampledShell_sourceEndpoint d V τ ρ s i α
      (fun j => relative y j + shift)‖ ≤ ‖c‖ * ‖K (fun j => relative y j + shift)‖ from ?_).trans
    (mul_le_mul_of_nonneg_left (hrow y shift) (norm_nonneg _))
  unfold hmsosSampledShell_sourceEndpoint
  dsimp only
  split
  · have hall (j : J) : ‖(if (α j).1.val % 2 = 0 then (τ (infraredLabelFlavor (α j).1))⁻¹
        else τ (infraredLabelFlavor (α j).1)) (relative y j + shift)‖ = 1 := by
      split <;> simp [hτ]
    simp only [norm_mul, norm_prod, hall, Finset.prod_const_one, mul_one, c, K, e]
    exact le_rfl
  · rw [mul_zero, norm_zero]
    positivity

end TiltedIsing.Impl.Transfer

end
