-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVSmoothOutgoing
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSlottedWord
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVSmoothReceiving
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldImageReadout
import Mathlib.Tactic

/-! # The two allowed receiving flavours of a signed UV slot -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The smooth outgoing slot has no coefficient at an assigned label of
the other colour. This follows on the complete signed image row. -/
theorem physicalT3_uvSmoothOutgoingVector_readout_zero_of_colour
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    (p : Fin (Fintype.card X[T]) × Fin 2) (a : Fin 4) (x : HexCoord ⧸ Γ[T])
    (ha : ∀ w : Fin 2, a ≠ if p.2 = 0 then jetWhiteLabel w else jetBlackLabel w) :
    physicalT3AssignedSiteReadout G (physicalT3UVSmoothOutgoingVector G S O cut r o p) a x = 0 := by
  simp only [physicalT3UVSmoothOutgoingVector, physicalT3AssignedSiteReadout_sum_smul]
  apply Finset.sum_eq_zero
  intro q _
  apply mul_eq_zero_of_right
  rw [show (∑ w : Fin 2, _) = ∑ w : Fin 2, (1 : ℂ) • _ from
    Finset.sum_congr rfl (fun _ _ => (one_smul ℂ _).symm)]
  simp only [physicalT3AssignedSiteReadout_sum_smul, physicalT3_uvSmoothSiteReadout_eq_fourier,
    ite_eq_right (ha _), mul_zero, Finset.sum_const_zero]

/-- The two flavour labels available to one fixed emitted colour. -/
@[expose] def physicalT3UVSlotLabels (c : Fin 2) : Fin 2 ↪ Fin 4 :=
  if c = 0 then ⟨jetWhiteLabel, by
    intro w v h
    have h' := congrArg Fin.val h
    simp only [jetWhiteLabel] at h'
    exact Fin.ext (by omega)⟩
  else ⟨jetBlackLabel, by
    intro w v h
    have h' := congrArg Fin.val h
    simp only [jetBlackLabel] at h'
    exact Fin.ext (by omega)⟩

/-- The signed chart of an emitted word on the active native readout.
The coefficient and its norm use the same smooth receiving slots. -/
theorem physicalT3_uvSmoothWord_projected_chart
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    {m n cap : ℕ} (e : Fin m → HexCoord ⧸ Γ[T]) (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hn : n < cap)
    (p : Fin (n+2) → Fin (Fintype.card X[T]) × Fin 2) (b : ℂ) :
    let D := movingNativeChart O
    let label i := physicalT3UVSlotLabels (p i).2
    let u i := physicalT3UVSmoothOutgoingVector G S O cut r o (p i)
    let F (w : Fin (n+2) → Fin 2) (x : Fin (n+2) → HexCoord ⧸ Γ[T]) :=
      b * ∏ i, physicalT3AssignedSiteReadout G (u i) (label i (w i)) (x i)
    let L (w : Fin (n+2) → Fin 2) : Fin (n+2) → JetLeg :=
      fun i => (label i (w i), JetMultiIndex.zero)
    let R a x := ((n+2).factorial : ℂ) * Function.extend L (fun w => F w x) (fun _ => 0) a
    let chart := sourcedJetChartOfDegree Γ[T] e 2 κ ρ s hρ hs n R
    let ψ (a : JetLeg) (x : HexCoord ⧸ Γ[T]) := physicalT3SiteGenerator G D (a,x)
    ∀ (active : GeneratorSpace G.modes →ₗ[ℂ] GeneratorSpace G.modes)
      (v : Fin (n+2) → GeneratorSpace G.modes), (∀ i, active (v i) = active (u i)) →
      ExteriorAlgebra.map active (sourcedJetChartPolynomial Γ[T] e κ ρ s cap ψ chart) =
        ExteriorAlgebra.map active (b • ExteriorAlgebra.ιMulti ℂ (n+2) v) ∧
      ‖chart‖ = (∑ w, ∑ x, (ρ * Real.sqrt s)^(n+2) / s^2 *
        (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim e x))) * ‖F w x‖)) := by
  intro D label u F L R chart ψ active v hactive
  obtain ⟨hPoly, hNorm⟩ :=
    sourcedJetChartOfDegree_slottedWord_readout_and_norm Γ[T] e κ ρ s hρ hs hn ψ label F
  refine ⟨?_,hNorm⟩
  let W := (ExteriorAlgebra.ιMulti ℂ (n+2) (M := GeneratorSpace G.modes)).toMultilinearMap
  let Q := HexCoord ⧸ Γ[T]
  let site (i : Fin (n+2)) (z : Fin 2 × Q) := ψ (label i z.1, JetMultiIndex.zero) z.2
  let recv (i : Fin (n+2)) (z : Fin 2 × Q) :=
    physicalT3AssignedSiteReadout G (u i) (label i z.1) z.2
  have hu (i : Fin (n+2)) : u i = ∑ z : Fin 2 × Q, recv i z • site i z := by
    rw [Fintype.sum_prod_type]
    have h := physicalT3_uvAssignedSiteReadout_reconstruct G D (u i)
    let f (a : Fin 4) := ∑ x : Q, physicalT3AssignedSiteReadout G (u i) a x •
      ψ (a, JetMultiIndex.zero) x
    change u i = ∑ w : Fin 2, f (label i w)
    rw [← Finset.sum_map Finset.univ (label i) f]
    refine h.symm.trans ?_
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    have hnone (w : Fin 2) : a ≠ label i w := by
      intro he
      apply ha
      exact Finset.mem_map.mpr ⟨w, Finset.mem_univ _, he.symm⟩
    dsimp only [f]
    apply Finset.sum_eq_zero
    intro x _
    have hz := physicalT3_uvSmoothOutgoingVector_readout_zero_of_colour G S O cut r o
      (p i) a x (fun w => by
        by_cases hc : (p i).2 = 0 <;> simpa [label, physicalT3UVSlotLabels, hc] using hnone w)
    rw [hz, zero_smul]
  have hWord : b • ExteriorAlgebra.ιMulti ℂ (n+2) u =
      ∑ w, ∑ x, F w x • ExteriorAlgebra.ιMulti ℂ (n+2) (fun i => ψ (L w i) (x i)) := by
    let eqv := Equiv.arrowProdEquivProdArrow (Fin (n+2)) (fun _ => Fin 2) (fun _ => Q)
    change b • W u = _
    rw [funext hu, W.map_sum, Finset.smul_sum]
    simp_rw [W.map_smul_univ, smul_smul]
    rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
    rfl
  change ExteriorAlgebra.map active (sourcedJetChartPolynomial Γ[T] e κ ρ s cap ψ chart) = _
  rw [hPoly, ← hWord, map_smul, map_smul, ExteriorAlgebra.map_apply_ιMulti,
    ExteriorAlgebra.map_apply_ιMulti]
  congr 2
  exact (funext hactive).symm

end TiltedIsing.Impl.RG.Packet3
