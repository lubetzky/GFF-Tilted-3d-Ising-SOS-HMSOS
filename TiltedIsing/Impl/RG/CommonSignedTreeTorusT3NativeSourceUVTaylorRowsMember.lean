-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVUniformWinding
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVScalarUnwrapped
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAnalytic
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVSelectedMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVChartReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeMultiplier
import TiltedIsing.Impl.RG.CriticalFlowNativeSourceRestriction
import TiltedIsing.Impl.RG.CoefficientRgSourceTupleExpansion
import Mathlib.Tactic

/-! # Scalar Taylor rows of the cutoff-zero UV comparison on the selected member -/

public section

namespace TiltedIsing.Impl.RG

/-- The labelled Taylor readout of a difference is the difference of the
readouts when both functions are smooth enough at the origin. -/
theorem coefficientRgSourceTaylorReadout_sub_of_contDiffAt {F : Finset CoefficientRgEdge}
    {f g : CoefficientRgFiniteSource F → ℂ} {m : ℕ}
    (hf : ContDiffAt ℂ m f 0) (hg : ContDiffAt ℂ m g 0) (e : Fin m → F) :
    coefficientRgSourceTaylorReadout (fun X => f X - g X) e =
      coefficientRgSourceTaylorReadout f e - coefficientRgSourceTaylorReadout g e := by
  unfold coefficientRgSourceTaylorReadout
  change (Nat.factorial m : ℂ)⁻¹ * iteratedFDeriv ℂ m (f - g) 0 _ = _
  rw [iteratedFDeriv_sub_apply hf hg, sub_apply]
  ring

namespace Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped NNReal ENNReal Topology FirstSourceGaussianBanach

attribute [local instance] uvExternalTopologicalAdd uvExternalBoundedSMul uvExternalContinuousSMul

/-- The scalar Taylor rows of the cutoff-zero UV defect from a bound on the
difference of the two labelled readouts. The bulk term is analytic and
bounded by `2` on a ball strictly larger than the doubled source disc, and
the common factor is at most one, so the principal branch is retained
(Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
noncomputable def physicalT3_nativeUVScalarTaylorRows_of_discMass_and_differenceBounds
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (ρ : ℝ) {E : Finset CoefficientRgEdge}
    (fast : ℝ × ℝ → ℂ)
    (hC : physicalTorusUVEffectiveSiteCovariance G S O cut ρ G.sites 0 =
      torusFirstTreesMovingSiteCovariance T G.twist fast)
    (bulkUV : CoefficientRgFiniteSource E → ℂ) {r K factor M R : ℝ}
    (hr : 0 ≤ r) (hK : 0 ≤ K) (hfactor : 0 ≤ factor) (hfactor₁ : factor ≤ 1)
    (hSmall : (E.card : ℝ) * K * r ≤ 1 / 2) (hR : 2 * r < R)
    (hzero : bulkUV 0 = 0) (hbulk : ∀ X, ‖X‖ < R → AnalyticAt ℂ bulkUV X)
    (hbulkNorm : ∀ X, ‖X‖ < R → ‖bulkUV X‖ ≤ 2)
    (hJet : ∀ i, physicalTorusUVJetFactor G S O 0 i ≠ 0) :
    let Z := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut ρ G.sites E
    let aug X := grassmannScalarPart G.modes (Z X)
    let order (X : CoefficientRgFiniteSource E) :=
      physicalTorusUVSiteLogOrder F β ξ hT G S O cut ρ G.sites X 0
    (∀ X, ‖X‖ ≤ 4 * r → Summable (fun k => ‖order X k‖) ∧ (∑' k, ‖order X k‖) ≤ M) →
    (∀ m (e : Fin (m+1) → E),
      ‖coefficientRgSourceTaylorReadout (fun X => Complex.log (aug X / aug 0)) e -
        coefficientRgSourceTaylorReadout bulkUV e‖ ≤ K^(m+1) * factor) →
    HmsosSampledScalarTaylorRows E r K factor
      (fun X => Complex.log (aug X / aug 0) - bulkUV X) := by
  intro Z aug order hMass hBound
  have hrad : ‖(0 : CoefficientRgFiniteSource E)‖ ≤ 4 * r := by
    rw [norm_zero]
    positivity
  have h₀ := (hMass 0 hrad).1
  have hAug0 : aug 0 ≠ 0 :=
    (physicalT3_nativeUVSourceScalar_of_summableOrders F β ξ hT G S O cut ρ 0 hJet h₀ h₀
      (by simp [Real.pi_pos])).1
  have ha : AnalyticAt ℂ aug 0 :=
    ((grassmannScalarPart G.modes).toContinuousLinearMap.analyticAt _).comp
      (physicalTorusCompensatedUVPolynomial_analyticAt F β ξ hT G S O cut ρ G.sites E 0)
  have hlog : AnalyticAt ℂ (fun X => Complex.log (aug X / aug 0)) 0 :=
    (ha.div_const (c := aug 0)).clog
      (by simpa only [div_self hAug0] using Complex.one_mem_slitPlane)
  have hbulk₀ : AnalyticAt ℂ bulkUV 0 := hbulk 0 (by rw [norm_zero]; linarith)
  refine physicalT3_nativeUVScalarTaylorRows_of_discMass_and_orderBounds F β ξ hT G S O cut ρ
    fast hC bulkUV hr hK hfactor hSmall hzero (fun X hX => hbulk X (by linarith))
    (fun X hX => ?_) hJet hMass ?_
  · have h := hbulkNorm X (by linarith)
    linarith [Real.pi_gt_three]
  · intro m e
    change ‖coefficientRgSourceTaylorReadout
      (fun X => Complex.log (aug X / aug 0) - bulkUV X) e‖ ≤ _
    rw [coefficientRgSourceTaylorReadout_sub_of_contDiffAt hlog.contDiffAt
      hbulk₀.contDiffAt e]
    exact hBound m e

end Packet3

namespace Weak51

open Dimers Filter Grassmann Lozenge Packet3 Transfer
open scoped ENNReal FirstSourceGaussianBanach Topology

local instance uvTaylorRowsMemberFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- On a supplied packet chosen under the common outer cap, the
cutoff-zero UV defect against the selected native bulk ultraviolet source
has scalar Taylor rows with the winding factor (Lemma 5.36 [`lem:finite-size-source-kernels`]). The
source radius and the row constant are chosen before temperature, the
torus and its twist. The selected UV source enters only through its
analyticity and the bound `2` on a ball of a radius `ρ` fixed in advance. -/
theorem physicalT3_nativeUV_selectedScalarTaylorRows_of_memberCaps
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet) (ε : ConditionalRGDegreeParameter)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (E : Finset CoefficientRgEdge) (hE : E.Nonempty) {support lo p ρ : ℝ}
    (hSupport : 0 < support) (hlo : 0 < lo) (hp : 0 < p)
    (hpressure : ∀ i : W.weights, p ≤ freeDimerPressure i.val) (hρ : 0 < ρ) :
    ∃ cap > (0 : ℝ), ∀ {s : {v : ℝ // 0 < v}} {b : ℝ} {P : VacuumPacketOneMember W support s b},
      s.val ≤ cap → b ≤ 1 →
      let field : {v : ℝ // 0 < v} := ⟨16 / ε.val, div_pos (by norm_num) ε.property.1⟩
      VacuumPlanarMemberOuterCap P.C field.val p →
      ∃ aCap : {v : ℝ // 0 < v}, ∀ a : {v : ℝ // 0 < v}, a.val ≤ aCap.val →
      ∃ r K c : ℝ, 0 < r ∧ 0 < K ∧ 0 < c ∧ (E.card : ℝ) * K * r ≤ 1 / 2 ∧
      ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
      ∀ (hb : β ∈ D.betaRange), ∃ N : ℕ,
      ∀ {x y : ℝ} (hx : (x,y) ∈ F.K) (i : W.weights) (d : ℝ) (sites : ℕ ≃ HexCoord)
        (z : DressedSourceParameter s.val b)
        (hm : firstBulkSourceMarkedNorm
          (movingFirstStepBulkKernel
            (Classical.choice (propFermionInputCoefficientSplitting D β hb (x,y)
              (coefficientRgSlopeMemSlice F.range hx β)))
            (P.K i) P.packingSize (P.packing i) sites z) a
            ⟨16 / ε.val, div_pos (by norm_num) ε.property.1⟩ 0 ≤ ENNReal.ofReal d)
        (coordinates : SourceCriticalCoordinates),
      let T : Packet8NativeTrajectoryAt hb hx i.val d :=
        ⟨W, support, s, b, P, i, rfl, sites, a, ε, z, hm, coordinates⟩
      (∀ X : CoefficientRgFiniteSource E, ‖X‖ < ρ →
        AnalyticAt ℂ (T.uvSource (E := E)) X ∧ ‖T.uvSource X‖ ≤ 2) →
      ∀ (torus : RGTorusShape) (hT : torus ∈ D.tori),
        N ≤ torus.scale → lo ≤ (torus.scale : ℝ) * (s.val / 2) →
      ∀ (G : CoefficientRgSampledPhysicalGrid torus), IsUnitTwist G.twist →
      ∀ (S : LastModeMovingCoordinates torus G.twist) (hS : S.family = P.fast i),
        (show DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar from hS ▸ S.member) = z →
      ∀ (r' : ℝ), r' ≠ 0 →
      let aug X := grassmannScalarPart G.modes
        (physicalTorusCompensatedUVPolynomial D β (x,y) hT G S T.outer (P.cut i) r' G.sites E X)
      Nonempty (HmsosSampledScalarTaylorRows E r K
        (Real.exp (-c * Real.sqrt ((torus.scale : ℝ) * (s.val / 2))))
        (fun X => Complex.log (aug X / aug 0) - T.uvSource X)) := by
  classical
  obtain ⟨capW,hcapW,hWind⟩ := physicalT3_nativeUV_selectedTaylor_le_of_memberCaps
    F W ε hexistence hparity E hSupport hlo hp hpressure
  obtain ⟨capM,hcapM,hMass⟩ := physicalT3_nativeUV_cutoffZeroDiscMass_of_memberCaps
    F W hexistence hparity E hSupport
  obtain ⟨capJ,hcapJ,hJet⟩ := physicalTorusUVJetFactors_of_supportBound support hSupport
  refine ⟨min capW (min capM capJ), lt_min hcapW (lt_min hcapM hcapJ), ?_⟩
  intro s b P hs hb field hOuter
  obtain ⟨aCap,hAt⟩ := hWind (hs.trans (min_le_left _ _)) hb hOuter
  obtain ⟨R,hR,hMass⟩ := hMass P (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsJ := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨aCap, fun a ha => ?_⟩
  obtain ⟨L,c,hL,hc,hWind⟩ := hAt a ha
  have hR' : (0 : ℝ) < R := hR
  let r := min ((R : ℝ) / 4) (min (ρ / 4) (1 / (2 * ((E.card : ℝ) * L + 1))))
  have hEL : 0 ≤ (E.card : ℝ) * L := by positivity
  have hr : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hrR : r ≤ (R : ℝ) / 4 := min_le_left _ _
  have hrρ : r ≤ ρ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hrE : r ≤ 1 / (2 * ((E.card : ℝ) * L + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hSmall : (E.card : ℝ) * L * r ≤ 1 / 2 := by
    have hpos : 0 < 2 * ((E.card : ℝ) * L + 1) := by positivity
    calc (E.card : ℝ) * L * r ≤ ((E.card : ℝ) * L + 1) * r :=
          mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ ≤ ((E.card : ℝ) * L + 1) * (1 / (2 * ((E.card : ℝ) * L + 1))) :=
          mul_le_mul_of_nonneg_left hrE (by positivity)
      _ = 1 / 2 := by field_simp
  refine ⟨r, L, c, hr, hL, hc, hSmall, ?_⟩
  filter_upwards [hWind, hMass] with β hWind hMass
  intro D hb
  obtain ⟨N₁,hWind⟩ := hWind hb
  obtain ⟨N₂,hMass⟩ := hMass hb
  refine ⟨max N₁ N₂, ?_⟩
  intro x y hx i d sites z hm coordinates T hUV torus hT hN hSize G hTw S hS hz r' hr'
  let n (V : Finset HexVertex) : ℕ := V.card + 1
  let enum (V : Finset HexVertex) (k : Fin (n V)) : HexVertex :=
    if h : k.val < V.card then (V.equivFin.symm ⟨k.val, h⟩).val else default
  let loc (V : Finset HexVertex) (v : HexVertex) : Fin (n V) :=
    if h : v ∈ V then (V.equivFin ⟨v, h⟩).castSucc else Fin.last _
  let site (V : Finset HexVertex) (k : Fin (n V)) : Pt := torusFirstStepModeCoordinates (enum V k).1
  have hSite : ∀ V v, v ∈ V → site V (loc V v) = torusFirstStepModeCoordinates v.1 := by
    intro V v hv
    have hlt : (V.equivFin ⟨v, hv⟩).val < V.card := (V.equivFin ⟨v, hv⟩).is_lt
    simp only [site, enum, loc, hv, ↓reduceDIte, Fin.val_castSucc, hlt, Fin.eta,
      Equiv.symm_apply_apply]
  have hξ := coefficientRgSlopeMemSlice F.range hx β
  let Q := Classical.choice (propFermionInputCoefficientSplitting D β hb (x,y) hξ)
  obtain ⟨e₀,he₀⟩ := hE
  cases S with
  | mk V z' discarded order J t scale hscale =>
    change V = P.fast i at hS
    subst V
    change z' = z at hz
    subst z'
    let S : LastModeMovingCoordinates torus G.twist := ⟨P.fast i,z,discarded,order,J,t,scale,hscale⟩
    intro aug
    have hBound (q : ℕ) (e : Fin (q+1) → E) := hWind hx i d sites z hm coordinates torus hT
      ((le_max_left _ _).trans hN) hSize G hTw S rfl rfl r' hr' e n loc site hSite
    obtain ⟨M,_,hDisc⟩ := hMass (x,y) hξ Q i torus hT ((le_max_right _ _).trans hN) G
      hTw.1 hTw.2.1 hTw.2.2 S rfl r' hr' ⟨e₀,he₀⟩
    have hChart : S.family.source.chart = kasteleynFamilyChart i.val := rfl
    have hScale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ P.d :=
      ((congrArg (· * s.val) (P.support_eq i)).trans P.d_eq.symm).le
    have hO : S2PhysicalChart S.family S.member (P.O i z) := P.chart i z
    let fast := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) (P.O i z) 0
    have hFourier : physicalTorusUVEffectiveSiteCovariance G S (P.O i z) (P.cut i) r' G.sites 0 =
        torusFirstTreesMovingSiteCovariance torus G.twist fast := by
      ext k l
      rw [physicalTorusUVEffectiveSiteCovariance_eq_nativeFourier G S (P.O i z) i.val P.d P.d_pos
        (P.angle i) hChart hScale hO (P.inside i) (P.cut i) (P.cut_eq i) (P.sep i) r' hr' 0 k l]
      simp only [fast, torusFirstTreesMovingSiteCovariance, torusFirstStepMovingPeriodicRow,
        Matrix.of_apply, Function.comp_apply, map_sub, mul_assoc]
    have hJ := hJet G S i.val (P.O i z) hChart (P.support_eq i).le hsJ hO 0
    have hfactor₁ : Real.exp (-c * Real.sqrt ((torus.scale : ℝ) * (s.val / 2))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.sqrt_nonneg _))
    exact ⟨physicalT3_nativeUVScalarTaylorRows_of_discMass_and_differenceBounds D β (x,y) hT G S
      (P.O i z) (P.cut i) r' fast hFourier (T.uvSource (E := E)) hr.le hL.le
      (Real.exp_pos _).le hfactor₁ hSmall (by linarith) (T.uvSource_zero E)
      (fun X hX => (hUV X hX).1) (fun X hX => (hUV X hX).2) hJ
      (fun X hX => hDisc X (by linarith)) hBound⟩

end Weak51

namespace Packet8NativeTrajectoryAt

open Filter Lozenge Packet3 Weak51
open scoped ENNReal NNReal

local instance uvTaylorRowsTrajectoryFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- On a support where the selected UV source has a power series at the
origin, its labelled Taylor readout is the tuple readout on the support of
the labels. -/
theorem uvSource_taylorReadout_eq_tupleReadout_of_powerSeries
    (T : Packet8NativeTrajectoryAt hb hx w d) {E : Finset CoefficientRgEdge}
    {p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall (T.uvSource (E := E)) p 0 r) {m : ℕ} (e : Fin m → E) :
    coefficientRgSourceTupleReadout (fun G => T.uvSource (E := G)) (Subtype.val ∘ e) =
      coefficientRgSourceTaylorReadout (T.uvSource (E := E)) e := by
  let G := coefficientRgSourceTupleSupport (Subtype.val ∘ e)
  have hGE : G ⊆ E := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (e i).property
  let e₀ (i : Fin m) : G := ⟨(e i).val, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  exact coefficientRgSourceTaylorReadout_eq_of_extension
    (coefficientRgSourceExtendTo G E) Metric.isOpen_eball (Metric.mem_eball_self hp.r_pos)
    hp.analyticOnNhd.contDiffOn_of_completeSpace
    (Filter.Eventually.of_forall (fun A => (T.uvSource_extend hGE A).symm))
    e₀ e (fun i => coefficientRgSourceExtendTo_single hGE (e₀ i))

/-- A power series of the selected UV source on a support and the geometric
bound on its tuple readouts give analyticity and the bound `2` on the
polydisc of radius `min r (1/(2C(|E|+1)))`. These are the bulk inputs of
`physicalT3_nativeUV_selectedScalarTaylorRows_of_memberCaps`. -/
theorem uvSource_analyticAt_and_norm_le_of_tupleBound
    (T : Packet8NativeTrajectoryAt hb hx w d) {E : Finset CoefficientRgEdge} {r C : ℝ}
    (hC : 0 < C) {p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ}
    (hp : HasFPowerSeriesOnBall (T.uvSource (E := E)) p 0 (ENNReal.ofReal r))
    (hUv : ∀ m (e : Fin m → CoefficientRgEdge),
      ‖coefficientRgSourceTupleReadout (fun G => T.uvSource (E := G)) e‖ ≤ C ^ m) :
    ∀ X : CoefficientRgFiniteSource E, ‖X‖ < min r (1 / (2 * C * ((E.card : ℝ) + 1))) →
      AnalyticAt ℂ (T.uvSource (E := E)) X ∧ ‖T.uvSource X‖ ≤ 2 := by
  intro X hX
  have hmem : X ∈ Metric.eball (0 : CoefficientRgFiniteSource E) (ENNReal.ofReal r) := by
    rw [Metric.mem_eball, edist_lt_ofReal, dist_zero_right]
    exact hX.trans_le (min_le_left _ _)
  refine ⟨hp.analyticAt_of_mem hmem, ?_⟩
  have hs := coefficientRgSourceTaylor_hasSum_of_powerSeries hp hmem
  have hsmall : (E.card : ℝ) * C * ‖X‖ ≤ 1 / 2 := by
    have h1 : ‖X‖ ≤ 1 / (2 * C * ((E.card : ℝ) + 1)) := (hX.trans_le (min_le_right _ _)).le
    have hpos : 0 < ((E.card : ℝ) + 1) * C := by positivity
    calc (E.card : ℝ) * C * ‖X‖ ≤ ((E.card : ℝ) + 1) * C * ‖X‖ := by
          nlinarith [mul_nonneg hC.le (norm_nonneg X)]
      _ ≤ ((E.card : ℝ) + 1) * C * (1 / (2 * C * ((E.card : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h1 hpos.le
      _ = 1 / 2 := by field_simp
  have hterm (m : ℕ) : ‖coefficientRgSourceTaylorSum m
      (coefficientRgSourceTaylorReadout (T.uvSource (E := E))) X‖ ≤ (1 / 2) ^ m := by
    have hb := norm_coefficientRgSourceTaylorSum_le m
      (coefficientRgSourceTaylorReadout (T.uvSource (E := E))) (C ^ m)
      (fun e => (T.uvSource_taylorReadout_eq_tupleReadout_of_powerSeries hp e) ▸ hUv m _) X
    have hx0 : 0 ≤ (E.card : ℝ) * C * ‖X‖ := by positivity
    calc _ ≤ (E.card : ℝ) ^ m * C ^ m * ‖X‖ ^ m := hb
      _ = ((E.card : ℝ) * C * ‖X‖) ^ m := by ring
      _ ≤ (1 / 2) ^ m := pow_le_pow_left₀ hx0 hsmall m
  rw [← hs.tsum_eq]
  exact tsum_of_norm_bounded hasSum_geometric_two hterm

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG

