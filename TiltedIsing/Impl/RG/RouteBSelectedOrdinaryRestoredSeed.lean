-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedOrdinarySeedFibre
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSelectedAuxiliaryWordPeriod
import TiltedIsing.Impl.RG.FiniteWindowEventualViaUV
import TiltedIsing.Impl.RG.RouteBSelectedOneMarkReceiver
import all TiltedIsing.Impl.RG.SelectedTwoSourceRestoredSeedOrder
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellIncrementNorm

/-! # Matching the ordinary UV orders of the physical and restored seeds -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The bare ordinary component of the restored state sums the same UV
orders as the physical compensated plane seed. The coupling order zero
has no positive-field contribution in the ordinary sector. -/
theorem routeB_restoredOrdinarySeed_hasSum_of_orderLimits
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (V : SelectedPlaneWords) (hV : RestoredSeed D g c V)
    {f : ℕ} (hf : 2 ≤ f) (he : Even f) (α : Fin f → Bool × Bool) (A B : ℕ → VM f 0)
    (hOrders : OrdinaryUVSeedOrderLimits (packet7InitialRadius D / 2)
      (packet7InitialRadius_half_pos D) f hf α A B) :
    ∀ E, MeasurableSet E → HasSum (fun r : ℕ =>
      ((g : ℂ) / (packet7C3Parameters D).discriminant)^(r+1) * A (r+1) E)
      (V f 0 (fun i => (α i, JetMultiIndex.zero)) Fin.elim0 E) := by
  classical
  let t := packet7InitialRadius D / 2
  have ht : 0 < t := packet7InitialRadius_half_pos D
  let γ := (g : ℂ) / (packet7C3Parameters D).discriminant
  let β : ReceiverLegs f := fun i => (α i, JetMultiIndex.zero)
  obtain ⟨U, _, hCut, hPeriod⟩ := hOrders
  obtain ⟨_, top, _, hSeed⟩ := hV
  obtain ⟨O, _, hO⟩ := hSeed f 0 he (by omega) (by omega) β Fin.elim0
  intro E hE
  obtain ⟨hVia, hSum⟩ := hO E hE
  let J (L : ℝ) : Ici (1 : ℝ) := ⟨max 1 (t*L), le_max_left ..⟩
  have hJ : Tendsto J atTop atTop := tendsto_atTop.2 fun X =>
    ((tendsto_id.const_mul_atTop ht).eventually_ge_atTop X.val).mono
      fun L hL => hL.trans (le_max_right 1 (t*L))
  have hLarge : ∀ᶠ L : ℝ in atTop, 1 ≤ t*L :=
    (tendsto_id.const_mul_atTop ht).eventually_ge_atTop 1
  have hOrdersEq (r : ℕ) : O r E = γ^r * A r E := by
    let F (L : ℝ) := if hL : 0 < L then seedOrder D g c top β Fin.elim0
      (.inl ⟨0, by omega⟩) r E L hL else 0
    obtain ⟨hCutO, hVolO⟩ := viaUVEventually_of_viaUV (hVia r)
    change ∀ᶠ L in atTop, Tendsto (F L) atTop (𝓝 (limUnder atTop (F L))) at hCutO
    change Tendsto (fun L => limUnder atTop (F L)) atTop (𝓝 (O r E)) at hVolO
    have hVol := ((tendsto_apply_of_variation (hPeriod r).1 E).comp hJ).const_mul (γ^r)
    refine tendsto_nhds_unique hVolO (hVol.congr' ?_)
    filter_upwards [hCutO, hLarge, eventually_gt_atTop (0 : ℝ)] with L hO hL hpos
    have hT : (J L).val = t*L := max_eq_right hL
    have hFixed := (hCut (J L) top r).1
    have hFixed' := tendsto_apply_of_variation
      (hFixed.congr (fun _ => VectorMeasure.etvDist_comm _ _)) E
    have hTest : Tendsto (F L) atTop (𝓝 (γ^r * U (J L) r E)) := by
      convert hFixed'.const_mul (γ^r) using 1
      funext M
      simp [F, hpos, seedOrder, β, γ, hT, t]
      left
      congr 2
    exact tendsto_nhds_unique hTest hO
  have hU0 (T : Ici (1 : ℝ)) : U T 0 = 0 := by
    have h := (hCut T top 0).1
    dsimp only at h
    simp only [nativeUVC3TopCoefficient_zeroCouplingOrder_at_zeroSources] at h
    exact (VectorMeasure.etvDist_eq_zero_iff _ _).mp (tendsto_nhds_unique tendsto_const_nhds h)
  have hA0 : A 0 = 0 := by
    have hEq (T : Ici (1 : ℝ)) :
        VectorMeasure.etvDist (U T 0) (A 0) = VectorMeasure.etvDist (A 0) 0 := by
      rw [hU0, VectorMeasure.etvDist_comm]
    exact (VectorMeasure.etvDist_eq_zero_iff _ _).mp
      (tendsto_nhds_unique (f := fun _ : ℝ => VectorMeasure.etvDist (A 0) 0)
        tendsto_const_nhds (((hPeriod 0).1.congr hEq).comp hJ))
  have hZero : O 0 E = 0 := by rw [hOrdersEq, hA0, zero_apply, mul_zero]
  rw [← hasSum_nat_add_iff' 1] at hSum
  simp only [Finset.range_one, Finset.sum_singleton, hZero, sub_zero] at hSum
  exact hSum.congr_fun fun r => (hOrdersEq (r+1)).symm

/-- The physical plane seed and the restored state's prepared order series
share their bare measures. The interpolated kinetic terms remain in the
physical fibre with their original signed weights. -/
theorem routeB_compensatedPlaneSeed_add_kinetic_of_restoredSeed
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (V : SelectedPlaneWords) (hV : RestoredSeed D g c V)
    (Y : ∀ q : SectorWord 0, VM q.1 0) (hY : finiteWindowCompensatedPlaneSeedRead D g Y)
    (k : ℕ) (α : Fin (2*(k+1)) → Bool × Bool) :
    let f := 2*(k+1)
    let q : SectorWord 0 := ⟨f, (fun i => (α i, JetMultiIndex.zero)), Fin.elim0⟩
    let t := packet7InitialRadius D/2
    let z := nativeStepRatio D (g : ℂ) 0
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt (t^3*Q.sqrtDisc) : ℂ)⁻¹
    let kin v := (volume.withDensityᵥ (shellInverseFourierInterpolation
      (fun p => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z v p))).map
        nativeCenteredKineticPositions
    ∀ E, MeasurableSet E → Y q E = prepared D g 0 V f 0 q.2.1 Fin.elim0 E +
      ∑' w : {w : ℤˣ // auxiliaryCompensatedSectorWord (.inr w) = q},
        (cast (congrArg (fun q : SectorWord 0 => VM q.1 0) w.property) ((-(1+z)⁻¹) • kin w.val)) E := by
  intro f q t z Q a kin E hE
  obtain ⟨A, B, hAB, hY⟩ := hY
  have hf : 2 ≤ f := by dsimp [f]; omega
  have he : Even f := ⟨k+1, by simp [f, two_mul]⟩
  have hSum := routeB_restoredOrdinarySeed_hasSum_of_orderLimits D g c V hV hf he α
    (A f hf α) (B f hf α) (hAB f hf α)
  exact routeB_preparedOrdinarySeed_add_kinetic_of_orderSums D g V k α
    (fun r => A f hf α (r+1)) kin A (fun _ => rfl) hSum (Y q) (hY q) E hE

/-- Above quadratic degree the physical ordinary plane seed and the
prepared restored seed agree setwise on every derivative label. -/
theorem routeB_compensatedPlaneSeed_eq_prepared_of_high_degree
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (V : SelectedPlaneWords) (hV : RestoredSeed D g c V)
    (Y : ∀ q : SectorWord 0, VM q.1 0) (hY : finiteWindowCompensatedPlaneSeedRead D g Y)
    {f : ℕ} (he : Even f) (hf : 2 < f) (β : ReceiverLegs f) :
    Y ⟨f, β, Fin.elim0⟩ = prepared D g 0 V f 0 β Fin.elim0 := by
  by_cases hβ : ∀ i, (β i).2 = JetMultiIndex.zero
  · obtain ⟨k, rfl⟩ : ∃ k, f = 2*(k+1) := by
      obtain ⟨l, hl⟩ := he
      exact ⟨l-1, by omega⟩
    let α (i : Fin (2*(k+1))) := (β i).1
    have hβ' : (fun i => (α i, JetMultiIndex.zero)) = β :=
      funext fun i => Prod.ext rfl (hβ i).symm
    ext E hE : 1
    rw [← hβ']
    have h := routeB_compensatedPlaneSeed_add_kinetic_of_restoredSeed D g c V hV Y hY k α E hE
    let q : SectorWord 0 := ⟨2*(k+1), (fun i => (α i, JetMultiIndex.zero)), Fin.elim0⟩
    haveI : IsEmpty {w : ℤˣ // auxiliaryCompensatedSectorWord (.inr w) = q} :=
      ⟨fun w => hf.ne' (congrArg Sigma.fst w.property).symm⟩
    simpa only [q, tsum_empty, add_zero] using h
  · have hv := routeB_restoredSeed_word_eq_zero_of_jet D g c V hV he (by omega)
      (by decide) β Fin.elim0 hβ
    obtain ⟨k, rfl⟩ : ∃ k, f = k+3 := ⟨f-3, by omega⟩
    have hz : prepared D g 0 V (k+3) 0 β Fin.elim0 = 0 := by simp [prepared, hv]
    rw [hz]
    let q : SectorWord 0 := ⟨k+3, β, Fin.elim0⟩
    haveI : IsEmpty (auxiliaryCompensatedSectorWord ⁻¹' {q}) := ⟨fun u => by
      have hu : auxiliaryCompensatedSectorWord u.val = q := u.property
      have hn (p : SectorWord 0) (hp : auxiliaryCompensatedSectorWord u.val = p) :
          ∀ i, (p.2.1 i).2 = JetMultiIndex.zero := by
        subst p
        intro i
        rfl
      exact hβ (hn q hu)⟩
    obtain ⟨_, _, _, hY⟩ := hY
    ext E hE : 1
    exact (hY q E hE).unique (hasSum_empty (β := auxiliaryCompensatedSectorWord ⁻¹' {q}))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
