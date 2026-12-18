-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBShortLagGroupedH3
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarDegreeCut
import TiltedIsing.Impl.RG.RouteBShortLagBandPair
import TiltedIsing.Impl.RG.SelectedTwoSourceHistorySum
import TiltedIsing.Impl.RG.RouteBReferenceAllocationReadout

/-! # The signed exchanged sums determine the band-tested degree and owner groups -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

private noncomputable def degreeOwnerKey (o : SelectedP180ShapeHistory) :
    Σ n : ℕ, (Fin (n+1) → ℕ) × (Fin 2 → Fin (n+1)) :=
  ⟨o.1.r, fun i => o.1.fields i - 2, fun l => (o.1.sourceSlots l).1⟩

private theorem degreeOwnerFourier_eq_exchangedSum
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (V : SelectedPlaneWords)
    (col : Colour) (q : Pl) (n : ℕ) (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1))
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (hInt : ∀ s : SelectedP180ScalarShape, routeBReceiverHistoryIntegrable D g j V s col)
    (hSummable : Summable (fun o : {o // degreeOwnerKey o = ⟨n,d,owner⟩} =>
      ∫ᵛ x, packet8ForwardPhase q (displacement D x)
        ∂[Bmul; selectedP180PlaneOccurrenceTerm D g j V col (.inr 1) o.val])) :
    (∑' o : {o // degreeOwnerKey o = ⟨n,d,owner⟩},
      ∫ᵛ x, packet8ForwardPhase q (displacement D x)
        ∂[Bmul; selectedP180PlaneOccurrenceTerm D g j V col (.inr 1) o.val]) =
      routeB_scalarDegreeOwnerExchangedSum D g j V col q d owner := by
  classical
  let fineKey (o : SelectedP180ShapeHistory) :
      Σ a : ℕ, SourceRGVacuumColorDatum (a+1) × (Fin 2 → Fin (a+1)) :=
    ⟨o.1.r, packet9RouteBVacuumDatum o.1, fun l => (o.1.sourceSlots l).1⟩
  let I := {o // degreeOwnerKey o = ⟨n,d,owner⟩}
  let J := {a : SourceRGVacuumColorDatum (n+1) × (Fin 2 → Fin (n+1)) //
    (a.1.degree,a.2) = (d,owner)}
  let read (o : SelectedP180ShapeHistory) := ∫ᵛ x, packet8ForwardPhase q (displacement D x)
    ∂[Bmul; selectedP180PlaneOccurrenceTerm D g j V col (.inr 1) o]
  let s := ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2
  let drop (a : Σ n : ℕ, SourceRGVacuumColorDatum (n+1) × (Fin 2 → Fin (n+1))) :
      Σ n : ℕ, (Fin (n+1) → ℕ) × (Fin 2 → Fin (n+1)) :=
    ⟨a.1,a.2.1.degree,a.2.2⟩
  have hdrop (o : SelectedP180ShapeHistory) : drop (fineKey o) = degreeOwnerKey o := by
    apply congrArg (Sigma.mk o.1.r)
    refine Prod.ext (funext fun l => ?_) rfl
    have h := packet9RouteBVacuumDatum_degree o.1 l
    change (packet9RouteBVacuumDatum o.1).degree l = o.1.fields l - 2
    omega
  have hn (o : I) : o.val.1.r = n := congrArg Sigma.fst o.property
  let keyAt (o : I) : SourceRGVacuumColorDatum (n+1) × (Fin 2 → Fin (n+1)) :=
    cast (congrArg (fun n => SourceRGVacuumColorDatum (n+1) × (Fin 2 → Fin (n+1))) (hn o))
      (fineKey o.val).2
  have hKeyAt (o : I) : fineKey o.val = ⟨n,keyAt o⟩ := by
    dsimp only [keyAt]
    exact Sigma.ext (hn o) (cast_heq _ _).symm
  let key (o : I) : J := ⟨keyAt o, sigma_mk_injective (i := n)
    ((congrArg drop (hKeyAt o)).symm.trans ((hdrop o.val).trans o.property))⟩
  have hkey (o : I) : fineKey o.val = ⟨n,(key o).val⟩ := hKeyAt o
  let e (a : J) : {o : I // key o = a} ≃
      {o : SelectedP180ShapeHistory // fineKey o = ⟨n,a.val⟩} :=
    { toFun := fun o => ⟨o.val.val, (hkey o.val).trans
        (congrArg (fun z : J => (⟨n,z.val⟩ : Σ u : ℕ, SourceRGVacuumColorDatum (u+1) × (Fin 2 → Fin (u+1)))) o.property)⟩
      invFun := fun o => ⟨⟨o.val, (hdrop o.val).symm.trans
        ((congrArg drop o.property).trans (congrArg (Sigma.mk n) a.property))⟩, by
          apply Subtype.ext
          exact sigma_mk_injective (i := n) ((hkey _).symm.trans o.property)⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  have hGrouped := ((hSummable.mul_left s).hasSum.tsum_fiberwise key).tsum_eq
  have hEx := routeB_occurrenceFourier_degreeOwner_eq_exchangedSum D g j V col q d owner hz
    (fun _ _ => complexMeasure_isFiniteMeasure_variation _) hInt
  have hs : s ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (planeHalf_pos D).ne')
  apply mul_left_cancel₀ hs
  rw [← tsum_mul_left]
  refine hGrouped.symm.trans (?_ : _ = _)
  refine (tsum_congr fun a => (e a).tsum_eq (fun o => s * read o.val)).trans ?_
  exact hEx

/-- Within a band, equality of exchanged sums at every degree and owner
identifies the corresponding anchored profile reads. -/
theorem routeB_colourOrderRegrouping_of_exchangedSums
    (D : AdaptedInfraredCutoffData) (g r : ℝ) (Y R : ℕ → SelectedPlaneWords)
    (hz : ∀ j, ‖nativeStepRatio D g j‖ ≤ 1/2)
    (hIntY : ∀ j col (s : SelectedP180ScalarShape), routeBReceiverHistoryIntegrable D g j (Y j) s col)
    (hIntR : ∀ j col (s : SelectedP180ScalarShape), routeBReceiverHistoryIntegrable D g j (R j) s col)
    (hY : ∀ j col, (∑' o : SelectedP180ShapeHistory,
      (selectedP180PlaneOccurrenceTerm D g j (Y j) col (.inr 1) o).variation univ) ≠ ⊤)
    (hR : ∀ j col, (∑' o : SelectedP180ShapeHistory,
      (selectedP180PlaneOccurrenceTerm D g j (R j) col (.inr 1) o).variation univ) ≠ ⊤)
    (hEq : ∀ j (col : Colour) (p : Pl), p ∈ Metric.ball 0 r →
      let k := packet8Refl p
      let q : Pl := WithLp.toLp 2 ![k.1,k.2]
      ∀ n (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1)),
        routeB_scalarDegreeOwnerExchangedSum D g j (Y j) col q d owner =
          routeB_scalarDegreeOwnerExchangedSum D g j (R j) col q d owner) :
    RouteBColourOrderRegrouping D g r Y R := by
  classical
  intro a ha j col G read N O key k
  rcases k with ⟨n,d,owner⟩
  by_cases hn : n+1 = N
  · let cut (l : Σ n : ℕ, (Fin (n+1) → ℕ) × (Fin 2 → Fin (n+1))) :
        Σ n : ℕ, (Fin (n+1) → ℕ) × (Fin 2 → Fin (n+1)) :=
      ⟨l.1, fun k => l.2.1 k - 2, l.2.2⟩
    let full (l : Σ n : ℕ, (Fin (n+1) → ℕ) × (Fin 2 → Fin (n+1))) :
        Σ n : ℕ, (Fin (n+1) → ℕ) × (Fin 2 → Fin (n+1)) :=
      ⟨l.1, fun k => l.2.1 k + 2, l.2.2⟩
    let d' (k : Fin (n+1)) := d k - 2
    by_cases hd : ∀ l, 2 ≤ d l
    swap
    · have hempty : IsEmpty {o : O // key o = ⟨n,d,owner⟩} := ⟨fun o => by
        let valid (k : Σ n : ℕ, (Fin (n+1) → ℕ) × (Fin 2 → Fin (n+1))) :=
          ∀ l, 2 ≤ k.2.1 l
        apply hd
        change valid ⟨n,d,owner⟩
        rw [← congrArg valid o.property]
        intro l
        obtain ⟨t, ht⟩ := o.val.val.1.fields_even l
        have hp := o.val.val.1.fields_positive l
        change 2 ≤ o.val.val.1.fields l
        omega⟩
      simp
    have hfull : full ⟨n,d',owner⟩ = ⟨n,d,owner⟩ := by
      apply congrArg (Sigma.mk n)
      exact Prod.ext (funext fun l => Nat.sub_add_cancel (hd l)) rfl
    have hcut (o : O) : cut (key o) = degreeOwnerKey o.val := rfl
    have hback (o : O) : full (degreeOwnerKey o.val) = key o := by
      apply congrArg (Sigma.mk o.val.1.r)
      refine Prod.ext (funext fun l => Nat.sub_add_cancel ?_) rfl
      obtain ⟨t, ht⟩ := o.val.1.fields_even l
      have hp := o.val.1.fields_positive l
      omega
    let I := {o // degreeOwnerKey o = ⟨n,d',owner⟩}
    let e : {o : O // key o = ⟨n,d,owner⟩} ≃ I :=
      { toFun := fun o => ⟨o.val.val, (hcut o.val).symm.trans (congrArg cut o.property)⟩
        invFun := fun o => ⟨⟨o.val, (congrArg (fun n : ℕ => n+1)
          (congrArg Sigma.fst o.property)).trans hn⟩,
          (hback _).symm.trans ((congrArg full o.property).trans hfull)⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    let : Countable SelectedP180ShapeHistory := selectedP180ShapeHistory_countable
    have hMeasure (V : SelectedPlaneWords)
        (hV : (∑' o : SelectedP180ShapeHistory,
          (selectedP180PlaneOccurrenceTerm D g j V col (.inr 1) o).variation univ) ≠ ⊤) :
        ∃ ν : VectorMeasure (Pos 0 2) ℂ, IsFiniteMeasure ν.variation ∧
          ∀ (F : Pos 0 2 → ℂ), Measurable F → ∀ C : ℝ, (∀ x, ‖F x‖ ≤ C) →
            HasSum (fun o : I => ∫ᵛ x, F x ∂[Bmul;
              selectedP180PlaneOccurrenceTerm D g j V col (.inr 1) o.val])
              (∫ᵛ x, F x ∂[Bmul; ν]) := by
      let μ (o : I) := selectedP180PlaneOccurrenceTerm D g j V col (.inr 1) o.val
      have hm : (∑' o : I, (μ o).variation univ) ≠ ⊤ :=
        ne_top_of_le_ne_top hV
          (ENNReal.tsum_comp_le_tsum_of_injective
            (show Function.Injective (Subtype.val : I → SelectedP180ShapeHistory) from
              Subtype.val_injective)
            (fun o => (selectedP180PlaneOccurrenceTerm D g j V col (.inr 1) o).variation univ))
      obtain ⟨_, ν, _, hν, _, _, _, hRead, _⟩ :=
        packet8_signedHistorySums_of_eventualMajorant (fun _ => μ) μ
          (fun o => (μ o).variation univ) hm (fun _ => le_rfl) (.of_forall fun _ _ => le_rfl)
          (fun _ => by simpa only [VectorMeasure.etvDist_self] using
            (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) atTop (𝓝 0)))
      exact ⟨ν, hν, hRead⟩
    obtain ⟨μ, hμ, hReadY⟩ := hMeasure (Y j) (hY j col)
    obtain ⟨ν, hν, hReadR⟩ := hMeasure (R j) (hR j col)
    let := hμ
    let := hν
    obtain ⟨hG, C, hC⟩ := pairKernel_bdd (a 0 (col 0)) (a 1 (col 1))
    have hG' : Measurable G := hG.measurable.comp (measurable_displacement D)
    have hSum (V : SelectedPlaneWords) :
        (∑' o : {o : O // key o = ⟨n,d,owner⟩}, read V o.val.val) =
          ∑' o : I, read V o.val :=
      e.tsum_eq (fun o => read V o.val)
    rw [hSum (Y j), hSum (R j)]
    refine (hReadY G hG' C (fun x => hC (displacement D x))).tsum_eq.trans
      (Eq.trans ?_ (hReadR G hG' C (fun x => hC (displacement D x))).tsum_eq.symm)
    refine routeB_bandPair_eq_of_fourier D r (a 0 (col 0)) (a 1 (col 1))
      (ha 0 (col 0)).1 (ha 0 (col 0)).2 μ ν ?_
    intro p hp k q
    let F (x : Pos 0 2) := packet8ForwardPhase q (displacement D x)
    have hf : Measurable F := (continuous_forwardPhase q).measurable.comp (measurable_displacement D)
    have hb (x) : ‖F x‖ ≤ 1 := (norm_forwardPhase _ _).le
    have hy := hReadY F hf 1 hb
    have hr := hReadR F hf 1 hb
    exact hy.tsum_eq.symm.trans ((degreeOwnerFourier_eq_exchangedSum D g j (Y j) col q n d' owner
      (hz j) (hIntY j col) hy.summable).trans ((hEq j col p hp n d' owner).trans
        ((degreeOwnerFourier_eq_exchangedSum D g j (R j) col q n d' owner
          (hz j) (hIntR j col) hr.summable).symm.trans hr.tsum_eq)))
  · have hempty : IsEmpty {o : O // key o = ⟨n,d,owner⟩} :=
      ⟨fun o => hn ((congrArg (fun n : ℕ => n+1)
        (congrArg Sigma.fst o.property)).symm.trans o.val.property)⟩
    simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
