-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySeedPrepared
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftCutoff
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftPlanarFinite
import all TiltedIsing.Impl.Reference.C3WardVacuumIncomingReadout
import all TiltedIsing.Impl.Reference.NativeUVInputC3DisplacementLimit
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftLimit
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair

/-! # UV removal in an auxiliary seed coefficient at fixed periods -/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem seedCoeff_eq_restoredPairedAtUnit
    (w : Window) (hL : 1 ≤ w.L) (B : ℝ) (hB : 0 < B) [Fact (0 < B)]
    (r : ℕ) (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B)))
    (hu : u.Nonempty) (he : Even u.card) :
    let o : Slots u.card 0 := .inl ⟨0,Finset.card_pos.mpr hu⟩
    seedCoeff w B r u =
      ∑ β : Fin u.card → Bool × Bool,
        (∏ i, if (β i).2 then -(1 : ℂ)⁻¹ else (1 : ℂ)⁻¹)⁻¹ *
          nativeSuccessorPairedJetCoord (packet7InitialRadius w.D) B B 1 u β (fun _ => [])
            ((lift w r Fin.elim0 β o).plane.map (fun x : Pos u.card 0 => (1 : ℝ) • x)) := by
  intro o
  have h := finiteWindow_seedCoeff_eq_nativePairedWords w hL B 1 hB one_pos 1 one_ne_zero
    r u hu he
  have hOne : (((1 : ℝ) : ℂ)^2)⁻¹ = 1 := by norm_num
  simpa only [hOne, one_mul] using h

/-- Each positive even auxiliary seed coordinate converges as the
physical UV cutoff is removed with both periods fixed. The limit
retains the signed restored reads on the limiting minimizing lift. -/
theorem finiteWindow_seedCoeff_cutoff_tendsto
    (D : AdaptedInfraredCutoffData) {L B : ℝ} (hL : 1 ≤ L)
    (hSize : 1 ≤ (packet7InitialRadius D / 2) * L) (hB : 0 < B)
    (r : ℕ) (hr : 0 < r)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius D) B)))
    (hu : u.Nonempty) (he : Even u.card) :
    let w (N : ℕ) : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
    ∃ v : ℂ, Tendsto (fun N => seedCoeff (w N) B r u) atTop (𝓝 v) := by
  classical
  intro w
  let f := u.card
  have hf : 0 < f := Finset.card_pos.mpr hu
  obtain ⟨k,hk⟩ := he
  have hf₂ : 2 ≤ f := by change u.card ≥ 2; omega
  have he' : Even f := ⟨k,hk⟩
  let o : Slots f 0 := .inl ⟨0,hf⟩
  let : Nonempty (Slots f 0) := ⟨o⟩
  let c := packet7InitialRadius D
  let : Fact (0 < B) := ⟨hB⟩
  let U (β : Fin f → Bool × Bool) (N : ℕ) : VM f 0 :=
    (lift (w N) r Fin.elim0 β o).plane
  have hCut (β : Fin f → Bool × Bool) : ∃ V : VM f 0,
      Tendsto (fun N => VectorMeasure.etvDist (U β N) V) atTop (𝓝 0) := by
    obtain ⟨V,_,_,hV⟩ := finiteWindow_ordinaryLift_cutoff_tendsto_etvDist
      D hL hSize r f hr hf₂ he' β o
    exact ⟨_,hV⟩
  choose V hV using hCut
  have hFin (β : Fin f → Bool × Bool) (N : ℕ) : IsFiniteMeasure (U β N).variation := by
    have hWeight (x : Pos f 0) : referencePlanar_steinerWeight 0 ((0 : ℝ) • x) = 1 := by
      simp [referencePlanar_steinerWeight, referenceUV_steinerTupleWeight, referenceUV_steinerWeight]
    have h := finiteWindowLift_planarSteinerMass_lt_top (w N) r hL he' 0 0 Fin.elim0 β o
    simp only [hWeight, lintegral_one] at h
    exact ⟨h⟩
  have hFinV (β : Fin f → Bool × Bool) : IsFiniteMeasure (V β).variation := by
    obtain ⟨N,hN⟩ := ((hV β).eventually_lt_const ENNReal.zero_lt_top).exists
    let : IsFiniteMeasure (U β N).variation := hFin β N
    exact finiteVariation_of_etvDist_lt_top _ (U β N) (by rwa [VectorMeasure.etvDist_comm])
  let Q (β : Fin f → Bool × Bool) (M : VM f 0) :=
    nativeSuccessorPairedJetCoord c B B 1 u β (fun _ => [])
      (M.map (fun x : Pos f 0 => (1 : ℝ) • x))
  let price (β : Fin f → Bool × Bool) : ℂ :=
    ∏ i, if (β i).2 then -(1 : ℂ)⁻¹ else (1 : ℂ)⁻¹
  have hQ (β : Fin f → Bool × Bool) :
      Tendsto (fun N => Q β (U β N)) atTop (𝓝 (Q β (V β))) := by
    let F := nativeOrdinaryLabelledRetainedRead c B B 1 ((basis _).coord u) β (fun _ => [])
    obtain ⟨hFm,H,hH⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded
      c B B 1 ((basis _).coord u) β (fun _ => [])
    let : IsFiniteMeasure (V β).variation := hFinV β
    have hp : Measurable (fun x : Pos f 0 => x ∘ (Sum.inl : Fin f → Slots f 0)) :=
      Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i)
    have h := wardRestoredPair_tendsto_of_etvDist B (fun x : Pos f 0 => F (x ∘ Sum.inl))
      (hFm.comp hp)
      H (fun x => hH (x ∘ Sum.inl)) (V β) (U β) (hFin β)
      ((hV β).congr (fun N => VectorMeasure.etvDist_comm _ _))
    have hMap (M : VM f 0) : M.map (fun x : Pos f 0 => (1 : ℝ) • x) = M := by
      simp only [one_smul, show (fun x : Pos f 0 => x) = id from rfl, VectorMeasure.map_id]
    simpa only [Q, hMap, nativeSuccessorPairedJetCoord, F,
      nativeOrdinaryLabelledRetainedRead, List.map_nil, Function.comp_apply] using h
  refine ⟨∑ β, (price β)⁻¹ * Q β (V β), ?_⟩
  refine (tendsto_finsetSum Finset.univ
    (fun β _ => tendsto_const_nhds.mul (hQ β))).congr fun N => ?_
  exact (seedCoeff_eq_restoredPairedAtUnit (w N) hL B hB r u hu he').symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
