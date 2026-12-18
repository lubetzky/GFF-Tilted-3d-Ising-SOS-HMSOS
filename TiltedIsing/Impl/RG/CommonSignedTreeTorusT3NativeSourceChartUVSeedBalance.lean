-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartFibre
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVNativeFieldCharge
import TiltedIsing.Impl.RG.JetKernelOneStepCarrier
import Mathlib.Tactic

/-! # Charge support of the signed ultraviolet seed rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

private theorem physicalT3_uvAllocatedSmoothChart_decode_unbalanced
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    {E : Finset CoefficientRgEdge} {k m n l g j : ℕ} (w : Fin m → E)
    (h : PhysicalTorusOuterHistory J[T,E] k g) (owner : Fin m → Fin k)
    (hn : n + 2 = physicalT3OuterEmittedDegree h)
    (e : Fin l → HexCoord ⧸ Γ[T]) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (a : Fin (j + 2) → JetLeg) (x : Fin (j + 2) → HexCoord ⧸ Γ[T])
    (ha : ¬ InfraredBalancedLabels (fun i => (a i).1)) :
    sourcedJetChartDecode Γ[T] e 2 κ ρ s
      (physicalT3_uvAllocatedSmoothChart F β ξ hT G S O cut r o w h owner hn e κ ρ s hρ hs)
      j a x = 0 := by
  unfold physicalT3_uvAllocatedSmoothChart
  rw [sourcedJetChartOfDegree_decode]
  by_cases heq : n = j
  · subst j
    let p := physicalT3OuterEmittingLabel h ∘ Fin.cast hn
    let slot (v : Fin (n + 2) → Fin 2) : Fin (n + 2) → JetLeg :=
      fun i => (physicalT3UVSlotLabels (p i).2 (v i), JetMultiIndex.zero)
    have hRange : a ∉ Set.range slot := by
      rintro ⟨v, rfl⟩
      apply ha
      let η := finCongr hn
      let b (i : Fin (physicalT3OuterEmittedDegree h)) : JetLeg :=
        (physicalT3UVSlotLabels (physicalT3OuterEmittingLabel h i).2 (v (η.symm i)),
          JetMultiIndex.zero)
      have hb : InfraredBalancedLabels (fun i => (b i).1) := by
        have hl (i : Fin (physicalT3OuterEmittedDegree h)) :
            (b i).1 = if (physicalT3OuterEmittingLabel h i).2 = 0 then
              jetWhiteLabel ((v ∘ η.symm) i) else jetBlackLabel ((v ∘ η.symm) i) := by
          dsimp only [b]
          unfold physicalT3UVSlotLabels
          split <;> simp_all
        rw [funext hl]
        exact physicalT3_uvNativeEmittingLabels_balanced h (v ∘ η.symm)
      rw [jetKernelOneStep_balanced_iff_charge] at hb ⊢
      have hSlot : slot v = b ∘ η := by
        funext i
        simp only [slot, p, b, Function.comp_apply, Equiv.symm_apply_apply]
        rfl
      rw [hSlot]
      change (∑ i, (jetKernelOneStepColorCharge ∘ b) (η i)) = 0
      rwa [Equiv.sum_comp]
    simp only [sourcedJetRowsOfDegree, dite_true]
    apply mul_eq_zero.mpr
    right
    exact Function.extend_apply' (f := slot) _ (fun _ => 0) a hRange
  · simp [sourcedJetRowsOfDegree, heq]

/-- Every allocated charged UV history contributes only balanced words
to the signed receiving chart. The vacuum contribution is zero here. -/
theorem physicalT3_uvSmoothChartRow_decode_unbalanced
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    {E : Finset CoefficientRgEdge} {m j : ℕ} (w : Fin (m + 1) → E)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (i : PhysicalT3UVChartFibre T w)
    (a : Fin (j + 2) → JetLeg) (x : Fin (j + 2) → HexCoord ⧸ Γ[T])
    (ha : ¬ InfraredBalancedLabels (fun j => (a j).1)) :
    let e := (fun e : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    sourcedJetChartDecode Γ[T] e 2 κ ρ s
      (physicalT3_uvSmoothChartRow F β ξ hT G S O cut r o w κ ρ s hρ hs i) j a x = 0 := by
  intro e
  dsimp only [physicalT3_uvSmoothChartRow]
  split
  · exact physicalT3_uvAllocatedSmoothChart_decode_unbalanced F β ξ hT G S O cut r o w
      _ _ _ e κ ρ s hρ hs a x ha
  · simp [sourcedJetChartDecode]

end TiltedIsing.Impl.RG.Packet3
