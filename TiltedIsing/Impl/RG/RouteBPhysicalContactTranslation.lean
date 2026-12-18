-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysical

import TiltedIsing.Impl.RG.SelectedPairSourceTranslation
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalProjection

/-! # Translation of the regenerated physical source contact -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Translating a physical edge transports its regenerated contact by
the Fermi character of the ordered external pair. -/
theorem packet8NativeRunYContact_eq_origin_mul_character
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (z : ℤ × ℤ) (r : Fin 3) (v u : Fin 2) :
    let a : Fin 2 → JetLeg := ![(jetBlackLabel v, JetMultiIndex.zero),
      (jetWhiteLabel u, JetMultiIndex.zero)]
    packet8NativeRunYContact T j (z, r) v u =
      packet8NativeRunYContact T j (0, r) v u *
        renormalizedLatticeCharacter (jetWordMomentum T.native.shell.p a)
          (selectedPatchFourierCoord z) := by
  intro a
  let t := selectedPatchFourierCoord z
  let e : CoefficientRgEdge := (0, r)
  let e' : CoefficientRgEdge := (z, r)
  let S (e : CoefficientRgEdge) (A : CoefficientRgFiniteSource {e}) :=
    sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
      (T.sourceField (E := {e})) j A
  let b (e : CoefficientRgEdge) : CoefficientRgFiniteSource {e} := fun _ => 1
  have hShift : movingSourceEdgeShift (selectedPatchFourierCoord t) e = e' := by
    simp [movingSourceEdgeShift_apply, t, selectedPatchFourierCoord, e, e']
  have hInitial (s : ℂ) : SourceRGRawTranslates T.native.shell.p t
      (T.sourceField (E := {e'}) (s • b e')) (T.sourceField (E := {e}) (s • b e)) := by
    have h := packet8NativeSourceField_translate_intrinsic T (E := {e}) t (fun _ => s)
    change SourceRGRawTranslates T.native.shell.p t
      (T.sourceField (E := ({e} : Finset CoefficientRgEdge).map
        (movingSourceEdgeShift (selectedPatchFourierCoord t)).toEmbedding) (fun _ => s))
      (T.sourceField (E := {e}) (fun _ => s)) at h
    have hUnit (e : CoefficientRgEdge) : s • b e = fun _ => s := by
      funext i
      change s * 1 = s
      exact mul_one s
    rw [hUnit e', hUnit e]
    have hFin : ({e} : Finset CoefficientRgEdge).map
        (movingSourceEdgeShift (selectedPatchFourierCoord t)).toEmbedding = {e'} := by
      simp only [Finset.map_singleton, Equiv.coe_toEmbedding, hShift]
    have hField := congrArg (fun E : Finset CoefficientRgEdge =>
      T.sourceField (E := E) (fun _ => s)) hFin
    exact hField ▸ h
  have hRaw (s : ℂ) := sourceRGSourceFieldDifference_translate T.native T.shells
    T.prescription T.compensated (T.sourceField (E := {e})) (T.sourceField (E := {e'}))
    t (s • b e) (s • b e') (hInitial s) j
  let phase := renormalizedLatticeCharacter (jetWordMomentum T.native.shell.p a) t
  have hDeriv (x : Fin 2 → ℤ × ℤ) :
      sourceRGRawOneSource (S e') (b e') 2 a (fun l => x l + t) =
        sourceRGRawOneSource (S e) (b e) 2 a x * phase := by
    simp only [sourceRGRawOneSource]
    rw [show (fun s : ℂ => S e' (s • b e') 2 a (fun l => x l + t)) =
      (fun s : ℂ => S e (s • b e) 2 a x * phase) from funext (fun s => hRaw s 2 a x)]
    exact deriv_mul_const_field phase
  change sourceRGRawBilinearReadout (sourceRGRawOneSource (S e') (b e')) v u =
    sourceRGRawBilinearReadout (sourceRGRawOneSource (S e) (b e)) v u * phase
  rw [← sourceRGRawBilinearReadout_translate (sourceRGRawOneSource (S e') (b e')) t v u]
  change (∑' x : Fin 2 → ℤ × ℤ, sourceRGRawOneSource (S e') (b e') 2 a (fun l => x l + t)) =
    (∑' x : Fin 2 → ℤ × ℤ, sourceRGRawOneSource (S e) (b e) 2 a x) * phase
  simp only [hDeriv, tsum_mul_right]

/-- The diagonal source contact on every positive shell is the native
density for the edge orientation. -/
theorem packet8NativeRunYPhysical_source_diag_succ_eq_density
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (z : ℤ × ℤ) (r : Fin 3) (v : Fin 2) :
    (packet8NativeRunYPhysical T).source (j + 1) (z,r) v v = T.density (j+1) r v := by
  change (packet8NativeRunY T).source (j + 1) (z,r) v v = _
  rw [packet8NativeRunY_source_succ]
  have h := packet8NativeRunYContact_eq_origin_mul_character T (j+1) z r v v
  change _ = _ * renormalizedLatticeCharacter
    (jetWordMomentum T.native.shell.p (jetQuadraticWord v JetMultiIndex.zero)) _ at h
  rw [jetQuadraticWord_momentum] at h
  have hPhase : renormalizedLatticeCharacter 0 (selectedPatchFourierCoord z) = 1 := by
    simp [renormalizedLatticeCharacter, sourceMomentumDot]
  rw [hPhase, mul_one, ← packet8NativeRunY_source_succ T j (0,r) v v,
    packet8NativeRunY_contact_eq_density] at h
  exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
