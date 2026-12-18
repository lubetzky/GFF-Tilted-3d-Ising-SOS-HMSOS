-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowJointSuccessorRead
public import TiltedIsing.Impl.RG.SelectedFiniteWindowIncomingWordPassages

/-! # One physical cutoff tail for all successor sector tables -/

public section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The ordinary receiving table has the signed full transfer at the
physical cutoff, together with its cutoff and period comparisons. -/
structure FiniteWindowOrdinarySuccessorTable (D : AdaptedInfraredCutoffData)
    (g κ κ' ρ : ℝ) (k : ℕ) where
  cutoff : Window → ℕ → ∀ q : SectorWord 0, VM q.1 0
  physical : ℝ → ∀ q : SectorWord 0, VM q.1 0
  plane : ∀ q : SectorWord 0, VM q.1 0
  price : PlaneInputIndex → ℝ≥0∞
  price_lt_top : ∀ p, price p < ⊤
  activity_lt_top : (∑' p, envelopeActivity ρ 1 k price p) < ⊤
  plane_le : ∀ q, Even q.1 → 0 < q.1 →
    (∫⁻ x, referencePlanar_steinerWeight κ' (((2 : ℝ)^k)⁻¹ • x) ∂(plane q).variation) ≤
      price ⟨q.1,0,q.2⟩
  physical_rows : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
    let T := packet7InitialRadius D/2*L
    let R := ((2 : ℝ)^k)⁻¹
    letI : Fact (0 < R*T) := ⟨mul_pos (stagedScale_pos k)
      (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
    (∀ q, Even q.1 → 0 < q.1 →
      (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ' (R • x) ∂(physical L q).variation) ≤ price ⟨q.1,0,q.2⟩) ∧
    (∀ᶠ N : ℕ in atTop,
      let w : Window := ⟨D,L,hL,N⟩
      StagedOrdinaryFullTransfer w g (cutoff w) ∧
      ∀ q, Even q.1 → 0 < q.1 →
        (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ' (R • x) ∂(cutoff w k q).variation) ≤ price ⟨q.1,0,q.2⟩) ∧
    ∀ q, Even q.1 → 0 < q.1 →
      Tendsto (fun N => VectorMeasure.etvDist (cutoff ⟨D,L,hL,N⟩ k q) (physical L q)) atTop (𝓝 0)
  period_tendsto : ∀ q, Even q.1 → 0 < q.1 → Tendsto (fun L : ℝ =>
    if hL : 0 < L then
      let T := packet7InitialRadius D/2*L
      let R := ((2 : ℝ)^k)⁻¹
      letI : Fact (0 < R*T) := ⟨mul_pos (stagedScale_pos k)
        (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
      ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(physical L q - plane q).variation
    else 0) atTop (𝓝 0)

/-- The read guards on a physical window, with the incoming prepared
word table fixed. The ordinary vacuum bound is read before division. -/
structure FiniteWindowOccurrenceSuccessorGuards
    (w : Window) (g : ℝ) (j : ℕ) (a : Fin 3 → Bool → ℂ) (U : SelectedPlaneWords) : Prop where
  stop : j+1 < jointStop w
  inverse_le : ‖(1+zAt w g (j+1))⁻¹‖ ≤ 9/8
  modes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L
  finite : ∀ f m β col, Even f → 0 < f → m ≤ 2 → IsFiniteMeasure (U f m β col).variation
  incoming : P267ConservingSectorJetsAt w g j U a
  ordinary : ∀ J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
    logNormalized (packet9PilotAmplitudeHistory w g J 0 (j+1)) = ordinary w g (j+1) w.L
  regularity : ∀ (B : 𝓢(ReferenceSamplingPlane, ℂ)) (col : Fin 2 → Fin 3),
    ScalarHistoryRegularity w g (packet9BareProfileFourier
      (fun i χ => a (col i) χ • ((w.L : ℂ) • B)) (packet9InitialDensity w.D g)) (jointStop w)
  vacuumLog :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z)
      (substitute (gmt20NativeShellInput P c w.L z (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))) n)‖)

private def sectorTables
    (u : ∀ q : SectorWord 0, VM q.1 0)
    (v : ∀ q : SectorWord 1, VM q.1 1)
    (w : ∀ q : SectorWord 2, VM q.1 2) : ∀ m : Fin 3, ∀ q : SectorWord m.val, VM q.1 m.val :=
  Fin.cases u (Fin.cases v (Fin.cases w (fun i => i.elim0)))

private theorem period_limit_of_positivePeriods {A : Type*} [TopologicalSpace A]
    (z : A) (f : {L : ℝ // 0 < L} → A) {x : A}
    (h : Tendsto f (comap Subtype.val atTop) (𝓝 x)) :
    Tendsto (fun L : ℝ => if hL : 0 < L then f ⟨L,hL⟩ else z) atTop (𝓝 x) := by
  have hRange : Set.range (Subtype.val : {L : ℝ // 0 < L} → ℝ) = Set.Ioi 0 := by
    ext L
    exact ⟨fun ⟨S,hS⟩ => hS ▸ S.property, fun hL => ⟨⟨L,hL⟩,rfl⟩⟩
  have hMap : map (Subtype.val : {L : ℝ // 0 < L} → ℝ) (comap Subtype.val atTop) = atTop := by
    apply Filter.map_comap_of_mem
    rw [hRange]
    exact eventually_gt_atTop 0
  rw [← hMap, tendsto_map'_iff]
  exact h.congr fun L => (dite_eq_left L.property).symm

/-- On the same window the outgoing ordinary, one-mark and two-mark words
share a finite price and give the signed ordered restrictions of the
actual prepared history. The price is chosen before both comparisons. -/
theorem P267MarkedRowsAt.succ_of_pricedSectorPassages
    (D : AdaptedInfraredCutoffData) (g κ κ' ρ B : ℝ) (j : ℕ) (a : Fin 3 → Bool → ℂ)
    (hκ : 0 < κ) (hκ' : κ < κ') (hρ : 0 < ρ) (hB : 0 < B)
    (O : FiniteWindowOrdinarySuccessorTable D g κ κ' ρ (j+1))
    (cap : ℝ≥0∞) (hCap : cap < ⊤) (hSmall : ENNReal.ofReal B * cap < 1)
    (hOrd : (∑' p, envelopeActivity ρ 0 (j+1) O.price p) < cap)
    (U : Window → SelectedPlaneWords)
    (S₁ : ∀ col, FiniteWindowSuccessorSectorPassage D j κ κ' ρ 1
      (fun w => finiteWindowUnarySuccessorPriced w g j κ' ρ (U w) col))
    (S₂ : ∀ col, FiniteWindowSuccessorSectorPassage D j κ κ' ρ 2
      (fun w => finiteWindowMixedSuccessorPriced w g j κ' ρ (U w) col))
    (hGuards : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      FiniteWindowOccurrenceSuccessorGuards ⟨D,L,hL,N⟩ g j a (U ⟨D,L,hL,N⟩)) :
    P267MarkedRowsAt D g κ κ' ρ B (j+1) a := by
  classical
  obtain ⟨M₁,hM₁,hA₁,hY₁,hV₁,hPer₁⟩ := FiniteWindowSuccessorSectorPassage.jointPrice hρ S₁
  obtain ⟨M₂,hM₂,hA₂,hY₂,hV₂,hPer₂⟩ := FiniteWindowSuccessorSectorPassage.jointPrice hρ S₂
  let W (w : Window) := sectorTables (O.cutoff w (j+1))
    (fun q => (S₁ q.2.2).cutoff ⟨w.L,w.pos⟩ w.M q)
    (fun q => (S₂ q.2.2).cutoff ⟨w.L,w.pos⟩ w.M q)
  let V (L : ℝ) := sectorTables (O.physical L)
    (fun q => if hL : 0 < L then (S₁ q.2.2).physical ⟨L,hL⟩ q else 0)
    (fun q => if hL : 0 < L then (S₂ q.2.2).physical ⟨L,hL⟩ q else 0)
  let Y := sectorTables O.plane (fun q => (S₁ q.2.2).plane q) (fun q => (S₂ q.2.2).plane q)
  let M : Fin 3 → PlaneInputIndex → ℝ≥0∞ := ![O.price,M₁,M₂]
  have hM (m : Fin 3) (p : PlaneInputIndex) : M m p < ⊤ := by
    fin_cases m
    exacts [O.price_lt_top p, hM₁ p, hM₂ p]
  have hA (m : Fin 3) : (∑' p, envelopeActivity ρ 1 (j+1) (M m) p) < ⊤ := by
    fin_cases m
    exacts [O.activity_lt_top,hA₁,hA₂]
  have hR : ((2 : ℝ)^(j+1))⁻¹ = ((2 : ℝ)^j)⁻¹ / 2 := stagedScale_succ j
  refine P267MarkedRowsAt.of_sectorTables D g κ κ' ρ B (j+1) a hκ hκ' hρ hB M hM hA cap hCap
    hSmall hOrd W V Y ?_ ?_ ?_ ?_
  · intro m
    fin_cases m
    · exact O.plane_le
    · intro q _ _
      rw [hR]
      exact hY₁ q
    · intro q _ _
      rw [hR]
      exact hY₂ q
  · intro m
    fin_cases m
    · exact O.physical_rows.mono fun L h hL => ⟨(h hL).1,(h hL).2.1.mono fun _ h => h.2,(h hL).2.2⟩
    · filter_upwards [eventually_comap.mp hV₁] with L h hL
      obtain ⟨hM,hN,hCut⟩ := h ⟨L,hL⟩ rfl
      refine ⟨?_,?_,?_⟩
      · intro q _ hq
        simp only [V,dite_eq_left hL,hR]
        exact hM q hq
      · refine hN.mono fun N hN q _ hq => ?_
        simp only [hR]
        exact hN.2 q hq
      · intro q _ hq
        simp only [V,dite_eq_left hL]
        exact hCut q hq
    · filter_upwards [eventually_comap.mp hV₂] with L h hL
      obtain ⟨hM,hN,hCut⟩ := h ⟨L,hL⟩ rfl
      refine ⟨?_,?_,?_⟩
      · intro q _ hq
        simp only [V,dite_eq_left hL,hR]
        exact hM q hq
      · refine hN.mono fun N hN q _ hq => ?_
        simp only [hR]
        exact hN.2 q hq
      · intro q _ hq
        simp only [V,dite_eq_left hL]
        exact hCut q hq
  · intro m
    fin_cases m
    · exact O.period_tendsto
    · intro q _ _
      exact (period_limit_of_positivePeriods 0 _ (hPer₁ q)).congr fun L => by
        by_cases hL : 0 < L
        · simp only [dite_eq_left hL,V,hR] <;> rfl
        · simp only [dite_eq_right hL]
    · intro q _ _
      exact (period_limit_of_positivePeriods 0 _ (hPer₂ q)).congr fun L => by
        by_cases hL : 0 < L
        · simp only [dite_eq_left hL,V,hR] <;> rfl
        · simp only [dite_eq_right hL]
  · filter_upwards [eventually_comap.mp hV₁,eventually_comap.mp hV₂,O.physical_rows,hGuards]
      with L h₁ h₂ hO hG hL
    filter_upwards [(h₁ ⟨L,hL⟩ rfl).2.1,(h₂ ⟨L,hL⟩ rfl).2.1,(hO hL).2.1,hG hL]
      with N hN₁ hN₂ hNO hNG
    let w : Window := ⟨D,L,hL,N⟩
    exact hNG.incoming.succ_of_pricedSectorRows hNG.stop κ' ρ (hκ.trans hκ') hρ hNG.inverse_le
      hNG.modes hNG.finite (O.cutoff w) hNO.1 (W w) rfl hNG.ordinary hNG.regularity
      (fun col => (S₁ col).cutoff ⟨L,hL⟩ N) (fun col => (S₂ col).cutoff ⟨L,hL⟩ N)
      (fun _ => rfl) (fun _ => rfl) hN₁.1 hN₂.1 hNG.vacuumLog

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
