-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVOrderAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVOrderGeometry
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVTorusSeries
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarExceptional
import Mathlib.Tactic

/-! # Uniform native zero-source ultraviolet vacuum comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal

noncomputable section

private theorem ofReal_norm_rootedRow_le {K : Type*} [DecidableEq K]
    (x : K) (cells : Finset K) (v : ℂ) :
    ENNReal.ofReal ‖if x ∈ cells then v / (cells.card : ℂ) else 0‖ ≤
      if x ∈ cells then ENNReal.ofReal ‖v‖ else 0 := by
  by_cases hx : x ∈ cells
  · rw [ite_eq_left hx, ite_eq_left hx, norm_div, Complex.norm_natCast]
    exact ENNReal.ofReal_le_ofReal (div_le_self (norm_nonneg _)
      (by exact_mod_cast Finset.card_pos.mpr ⟨x,hx⟩))
  · simp only [ite_eq_right hx, norm_zero, ENNReal.ofReal_zero, le_rfl]

private theorem uv_rooted_tag_mass_le {K I : Type*} [DecidableEq K] (x : K) (cells : I → Finset K)
    (v : I → ℂ) (tag : I → Prop) [DecidablePred tag] :
    (∑' a, if tag a then ENNReal.ofReal
      ‖if x ∈ cells a then v a / ((cells a).card : ℂ) else 0‖ else 0) ≤
    (∑' a, if x ∈ cells a ∧ tag a then ENNReal.ofReal ‖v a‖ else 0) := by
  apply ENNReal.tsum_le_tsum
  intro a
  by_cases ha : tag a
  · simp only [ha, and_true, ite_true]
    exact ofReal_norm_rootedRow_le x (cells a) (v a)
  · simp only [ha, and_false, ite_false, le_rfl]

private theorem uv_mass_mul_rate_le {B t rate : ℝ} (hB : 0 ≤ B)
    (hRate : 0 ≤ rate) (h : rate ≤ t) :
    ENNReal.ofReal rate * ENNReal.ofReal B ≤ ENNReal.ofReal (B*t) := by
  rw [← ENNReal.ofReal_mul hRate, mul_comm rate B]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h hB)

private theorem uv_planar_rooted_orderMass_finite
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (f : HexCoord → ℂ) (σ μ M : ℝ)
    (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) :
    let I k := Σ p : Fin (k+1) → TorusFirstTreesPlanarInput, VacuumBarePlanarHistory p
    (∑' a : Σ k, I k, if 0 ∈ physicalT3NativeUVPlanarCells a.2.1 then
      ENNReal.ofReal (((∏ v, Real.exp (σ * (a.2.1 v).edges.card)) *
        vacuumBarePlanarLineWeight a.2.1 (firstIntegrationSpatialWeight μ) a.2.2) *
          ‖physicalT3NativeUVPlanarRow D β ξ w f a.2.1 a.2.2‖) else 0) ≤ ENNReal.ofReal M →
    ∀ k, (∑' a : I k, ENNReal.ofReal ‖physicalT3NativeUVPlanarRootedRow D β ξ w f a.1 a.2‖) ≠ ⊤ := by
  intro I hMass k
  rw [ENNReal.tsum_sigma'] at hMass
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((ENNReal.tsum_le_tsum (fun a : I k => ?_)).trans ((ENNReal.le_tsum k).trans hMass))
  refine (ofReal_norm_rootedRow_le 0 (physicalT3NativeUVPlanarCells a.1)
    (physicalT3NativeUVPlanarRow D β ξ w f a.1 a.2)).trans ?_
  by_cases hr : 0 ∈ physicalT3NativeUVPlanarCells a.1
  · simp only [ite_eq_left hr]
    apply ENNReal.ofReal_le_ofReal
    apply le_mul_of_one_le_left (norm_nonneg _)
    apply one_le_mul_of_one_le_of_one_le
    · exact Finset.one_le_prod₀ fun _ _ => Real.one_le_exp (mul_nonneg hσ (Nat.cast_nonneg _))
    · unfold vacuumBarePlanarLineWeight vacuumCoordinateLineWeight
      exact Finset.one_le_prod₀ fun _ _ => Real.one_le_exp (mul_nonneg hμ (Real.sqrt_nonneg _))
  · simp only [ite_eq_right hr, le_rfl]

/-- The native cutoff-zero interacting vacuum orders and the independent
planar UV orders have absolute total difference at most `δ` after the
common size threshold. The three types of bounds are spent on their own
carriers, with torus volume inserted only after the rooted split. -/
theorem physicalT3_nativeUVOrderComparison_on_member
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : CoefficientRgCompactLiquidWeightSet) {support H lo p : ℝ}
    (hSupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo) (hp : 0 < p) :
    ∃ cap > 0, ∀ {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
      (∀ i : W.weights, p ≤ freeDimerPressure i.val) →
    ∀ᶠ β : ℝ in atTop, let D := F.slice β
    ∀ (hβ : β ∈ D.betaRange) (δ : ℝ), 0 < δ → ∃ N₀ : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
      (_Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
      {T : RGTorusShape} (hT : T ∈ D.tori), N₀ ≤ T.scale →
    rgTorusShapeNorm T ≤ H → lo ≤ (T.scale : ℝ) * (s.val / 2) → 2 * H < (T.scale : ℝ) →
    ∀ (i : W.weights) (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
      (G : CoefficientRgSampledPhysicalGrid T), IsUnitTwist G.twist →
    ∀ (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i),
      hf ▸ frame.member = z → ∀ r : ℝ, r ≠ 0 →
    let O := P.O i z
    let f := physicalVacuumNativeLatticeRow (P.fast i) z O 0
    let order := physicalTorusUVSiteLogOrder D β ξ hT G frame O (P.cut i) r G.sites
      (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) 0
    let bulk := physicalT3NativeUVPlanarOrder D β ξ i.val f
    let diff k := ‖order k - (rgTorusVolume T : ℂ) * bulk k‖
    Summable (fun k => ‖bulk k‖) ∧ Summable diff ∧ (∑' k, diff k) ≤ δ := by
  obtain ⟨capT,hcapT,hTorus⟩ := physicalT3_nativeUVTorusSeries_on_member F hexistence hparity
    hSupport hH hlo hp
  obtain ⟨capP,hcapP,hPlanar⟩ := physicalT3_nativeUVPlanarSeries_on_member F hexistence hparity hSupport hp
  obtain ⟨capB,hcapB,hBulk⟩ := physicalT3_nativeUVPlanarOrders_on_member F hexistence hparity hSupport hp
  obtain ⟨capS,hcapS,hShort⟩ := physicalT3_nativeUVShortRootMass_on_member F hexistence hparity
    W hSupport hH hlo hp
  obtain ⟨capI,hcapI,hStencil⟩ := physicalT3_nativeUVStencilReserves_on_member W hSupport hH hlo hp
  refine ⟨min capT (min capP (min capB (min capS capI))),
    lt_min hcapT (lt_min hcapP (lt_min hcapB (lt_min hcapS hcapI))), ?_⟩
  intro s b P hs hPressure
  obtain ⟨μT,σT,BT,hμT,hσT,hBT,hTorus⟩ := hTorus P
    (hs.trans (min_le_left ..)) hPressure
  have hs' := hs.trans (min_le_right ..)
  obtain ⟨μP,σP,BP,hμP,hσP,hBP,hPlanar⟩ := hPlanar P
    (hs'.trans (min_le_left ..)) hPressure
  have hs'' := hs'.trans (min_le_right ..)
  obtain ⟨_,_,hBulk⟩ := hBulk P (hs''.trans (min_le_left ..)) hPressure
  have hs''' := hs''.trans (min_le_right ..)
  obtain ⟨μS,BS,hμS,hBS,hShort⟩ := hShort P (hs'''.trans (min_le_left ..)) hPressure
  obtain ⟨_,_,_,_,hStencil⟩ := hStencil s b P (hs'''.trans (min_le_right ..))
  let cT := min (σT / 2) μT
  let cP := min (σP / 2) μP
  have hcT : 0 < cT := lt_min (by positivity) hμT
  have hcP : 0 < cP := lt_min (by positivity) hμP
  have hcTσ : 2*cT ≤ σT := by
    have h : cT ≤ σT / 2 := min_le_left ..
    linarith
  have hcPσ : 2*cP ≤ σP := by
    have h : cP ≤ σP / 2 := min_le_left ..
    linarith
  obtain ⟨gT,hgT,hSizeT⟩ := vacuumTreeSplit_endpointSizeRate_common F hσT
  obtain ⟨gP,hgP,hSizeP⟩ := vacuumTreeSplit_endpointSizeRate_common F hσP
  let d := Real.sqrt (1 / (24 * max H F.shapeConstant))
  have hd : 0 < d := Real.sqrt_pos.mpr (by
    exact div_pos one_pos (mul_pos (by norm_num) (hH.trans_le (le_max_left _ _))))
  let c := min (μS*d) (min (cT*d) (min (cP*d) (min gT gP)))
  have hc : 0 < c := lt_min (mul_pos hμS hd)
    (lt_min (mul_pos hcT hd) (lt_min (mul_pos hcP hd) (lt_min hgT hgP)))
  have hcS : c ≤ μS*d := min_le_left ..
  have hcT' : c ≤ cT*d := (min_le_right ..).trans (min_le_left ..)
  have hcP' : c ≤ cP*d := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hcg : c ≤ min gT gP := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  filter_upwards [hTorus,hPlanar,hBulk,hShort] with β hTorus hPlanar hBulk hShort
  intro D hβ δ hδ
  obtain ⟨Nt,hTorus⟩ := hTorus hβ
  obtain ⟨Ns,hShort⟩ := hShort hβ
  obtain ⟨Nδ,hNδ⟩ := physicalT3_nativeUV_volumeDecay_eventually H c (BS + (BT+BT) + (BP+BP+BP))
    hH hc (by positivity) δ hδ
  refine ⟨max (max Nt Ns) Nδ, ?_⟩
  intro ξ hξ Q T hT hN hShape hScale hSize i z G hy S hf hz r hr
  cases S with
  | mk family member discarded n J q scale hScale' =>
    change family = P.fast i at hf
    subst family
    change member = z at hz
    subst member
    let S : LastModeMovingCoordinates T G.twist := ⟨P.fast i,z,discarded,n,J,q,scale,hScale'⟩
    intro O f order bulk diff
    let cut := P.cut i
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let Γ := rgPeriodLattice T.basis
    let sizeCut := min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)
    let cutoff := vacuumTreeSystole T / 4
    let N := (T.scale : ℝ)
    let input {k : ℕ} (u : Fin (k+1) → RGTorusPattern T) (v : Fin (k+1)) :
        TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) := .inl (u v)
    let A k := Σ u : Fin (k+1) → RGTorusPattern T, VacuumTorusTupleHistory (input u)
    let B k := Σ u : Fin (k+1) → TorusFirstTreesPlanarInput, VacuumBarePlanarHistory u
    let cells {k : ℕ} (u : Fin (k+1) → RGTorusPattern T) :=
      witnessFirstStepVacuumCells ⟨k,input u⟩
    let torus (a : Σ k, A k) := physicalTorusOuterHistoryRow D β ξ hT cut G.twist 0 C 0 ∅
      ⟨input a.2.1,a.2.2⟩
    let torusRoot (a : Σ k, A k) := if (0 : HexCoord ⧸ Γ) ∈ cells a.2.1 then
      torus a / ((cells a.2.1).card : ℂ) else 0
    let planarRoot (b : Σ k, B k) := physicalT3NativeUVPlanarRootedRow D β ξ i.val f b.2.1 b.2.2
    have hWeight : cut.cutoff.weights = i.val := by
      rw [show cut = P.cut i from rfl, P.cut_eq i]
      rfl
    have hCov := (hStencil hShape hScale i z G hy S rfl rfl r hr).2.2.1
    have hGeo (k : ℕ) := physicalT3_nativeUVOrderGeometry_of_periodization
      D β hβ ξ hξ hT G hy S O cut r k hCov
    choose ref x shift refPlane short shortPlane e hproj hroot hx hNear hChange hLong hSizeEq hPlanarComp
      using hGeo
    have hShortMass := hShort ξ hξ Q hT ((le_max_right Nt Ns).trans ((le_max_left _ _).trans hN))
      hShape hScale i z G hy S rfl rfl r hr ref (fun k u h => short k ⟨u,h⟩)
      (fun k u _ => x k u) (fun k u h => shift k ⟨u,h⟩) hproj
      (fun k u h => hx k ⟨u,h⟩) (fun k u h => hNear k ⟨u,h⟩) 0
    have hM₀ : (∑' h : Σ k, {a // short k a}, ENNReal.ofReal
        ‖torusRoot ⟨h.1,h.2.val⟩ - planarRoot ⟨h.1,(e h.1 h.2).val⟩‖) ≤
        ENNReal.ofReal (BS * Real.exp (-μS * Real.sqrt (3*cutoff))) := by
      as_aux_lemma =>
        let H (h : Σ k, A k) := if (∀ v, (rgTorusPatternSize (h.2.1 v) : ℝ) < sizeCut) ∧
            short h.1 h.2 ∧ (0 : HexCoord ⧸ Γ) ∈ cells h.2.1 then
          ENNReal.ofReal (physicalT3NativeUVShortChangeMass D β ξ hT G S O cut r
            ⟨input h.2.1,h.2.2⟩ (x h.1 h.2.1) (shift h.1 h.2)) else 0
        let j (h : Σ k, {a // short k a}) : Σ k, A k := ⟨h.1,h.2.val⟩
        have hj : Function.Injective j := by
          rintro ⟨k,a⟩ ⟨l,b⟩ he
          have hkl : k = l := congrArg Sigma.fst he
          subst l
          exact congrArg (Sigma.mk k) (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp he).2))
        refine (ENNReal.tsum_le_tsum (g := H ∘ j) (fun h => ?_)).trans
          ((ENNReal.tsum_comp_le_tsum_of_injective hj H).trans ?_)
        · change _ ≤ H ⟨h.1,h.2.val⟩
          rw [show H ⟨h.1,h.2.val⟩ = _ from ite_eq_left
            ⟨(hroot h.1 h.2.val h.2.property).1,h.2.property,(hroot h.1 h.2.val h.2.property).2⟩]
          apply ENNReal.ofReal_le_ofReal
          have hC := hChange h.1 h.2
          simpa only [hWeight] using hC
        · simpa only [cutoff, mul_div_assoc] using hShortMass
    have hTor := (hTorus ξ hξ Q hT ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
      hShape hScale hSize i z G hy S rfl rfl r hr).1 0
    have hPla := hPlanar hβ ξ hξ Q i z 0
    have hPla' : (∑' a : Σ k, B k, if 0 ∈ physicalT3NativeUVPlanarCells a.2.1 then
        ENNReal.ofReal (((∏ v, Real.exp (σP * (a.2.1 v).edges.card)) *
          vacuumBarePlanarLineWeight a.2.1 (firstIntegrationSpatialWeight μP) a.2.2) *
            ‖physicalT3NativeUVPlanarRow D β ξ i.val f a.2.1 a.2.2‖) else 0) ≤ ENNReal.ofReal BP := by
      simpa only [physicalT3_nativeUVPlanarCells_mem_iff] using hPla
    have hTorTail := physicalT3_nativeUVTorusTailMass_of_weightedMass D β ξ hT G.twist
      cut C 0 σT μT cT cutoff sizeCut hcT.le hcTσ (min_le_right ..) (ENNReal.ofReal BT)
      (fun a v => .inl (ref a.1 a.2.1 v)) (by
        intro a ha v
        have h := (torusFirstStepPlanarPatternProjection_eq_some_iff T _ _).mp (hproj a.1 a.2.1 ha v)
        obtain ⟨hι,hπ⟩ := h
        change ((rgPlanarPatternEdges (ref a.1 a.2.1 v)).card : ℝ) = (rgTorusPatternSize (a.2.1 v) : ℝ)
        rw [rgPlanarPatternEdges_card, ← hπ, torusFirstStep_projectPlanarPattern_size]) hTor
    have hPlaLong := physicalT3_nativeUVPlanarTailMass_of_reference_and_weightedMass
      D β ξ i.val f σP μP cP cutoff hcP.le hcPσ (min_le_right ..) (ENNReal.ofReal BP)
      (fun a => refPlane a.1 a.2) (fun a => hSizeEq a.1 a.2) hPla'
    have hPlaLarge := physicalT3_nativeUVPlanarExceptionalMass_of_weightedMass
      D β ξ i.val f σP μP sizeCut hσP.le hμP.le (ENNReal.ofReal BP) hPla'
    have hPlaNonEmbed := physicalT3_nativeUVPlanarNonembeddedMass_of_weightedMass
      D β ξ i.val f T σP μP cP hcP.le hcPσ (min_le_right ..) (ENNReal.ofReal BP) hPla'
    let t := Real.exp (-c * Real.sqrt N)
    have ht : 0 ≤ t := Real.exp_nonneg _
    have hCut : d * Real.sqrt N ≤ Real.sqrt cutoff := by
      have h := vacuumTreeSystole_quarter_ge D hT
        ((F.shapeConstant_bound β hβ).trans (le_max_right H F.shapeConstant))
      change N / (24 * max H F.shapeConstant) ≤ cutoff at h
      calc
        _ = Real.sqrt (1 / (24 * max H F.shapeConstant) * N) :=
          (Real.sqrt_mul (by positivity : 0 ≤ 1 / (24 * max H F.shapeConstant)) N).symm
        _ = Real.sqrt (N / (24 * max H F.shapeConstant)) := by
          rw [one_div, div_eq_mul_inv, mul_comm]
        _ ≤ _ := Real.sqrt_le_sqrt h
    have hExp (w : ℝ) (hw : 0 ≤ w) (hw' : c ≤ w*d) :
        Real.exp (-w * Real.sqrt cutoff) ≤ t := by
      apply Real.exp_le_exp.mpr
      have h := (mul_le_mul_of_nonneg_right hw' (Real.sqrt_nonneg N)).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hCut hw)
      linarith
    have hCt : 0 ≤ cutoff := (by positivity :
      0 ≤ (T.scale : ℝ) / (24 * max H F.shapeConstant)).trans
      (vacuumTreeSystole_quarter_ge D hT
        ((F.shapeConstant_bound β hβ).trans (le_max_right H F.shapeConstant)))
    have hM' : BS * Real.exp (-μS * Real.sqrt (3*cutoff)) ≤ BS*t := by
      apply mul_le_mul_of_nonneg_left _ hBS.le
      refine le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt ?_)
        (neg_nonpos.mpr hμS.le))) (hExp μS hμS.le hcS)
      linarith
    have hN₁ : 1 ≤ (T.scale : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt T.scale.property
    have hTailSize (σ g : ℝ) (hg : c ≤ g)
        (hSize : Real.exp (-σ * sizeCut) ≤ Real.exp (-g * Real.sqrt N)) :
        Real.exp (-σ * sizeCut) ≤ t :=
      hSize.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg hg) (Real.sqrt_nonneg _)))
    have hST := hTailSize σT gT (hcg.trans (min_le_left ..)) (by
      simpa only [sizeCut, N, D, mul_one, mul_assoc] using hSizeT β hβ T hN₁ 1 zero_le_one le_rfl)
    have hSP := hTailSize σP gP (hcg.trans (min_le_right ..)) (by
      simpa only [sizeCut, N, D, mul_one, mul_assoc] using hSizeP β hβ T hN₁ 1 zero_le_one le_rfl)
    let tl (a : Σ k, A k) := (∀ v, (rgTorusPatternSize (a.2.1 v) : ℝ) < sizeCut) ∧
      cutoff ≤ (∑ v, vacuumInputConnectingLength (.inl (ref a.1 a.2.1 v))) +
        ∑ l, momentumNorm (rgIntegerDisplacement (physicalT3NativeUVTorusDisplacement a.2.2 l))
    let tx (a : Σ k, A k) := ∃ v, sizeCut ≤ (rgTorusPatternSize (a.2.1 v) : ℝ)
    let tMass (a : Σ k, A k) := ENNReal.ofReal ‖torusRoot a‖
    let pMass (a : Σ k, B k) := ENNReal.ofReal ‖planarRoot a‖
    have tTail (tag : (Σ k, A k) → Prop) [DecidablePred tag] :
        (∑' a, if tag a then tMass a else 0) ≤
          ∑' a, if (0 : HexCoord ⧸ Γ) ∈ cells a.2.1 ∧ tag a then ENNReal.ofReal ‖torus a‖ else 0 :=
      uv_rooted_tag_mass_le (0 : HexCoord ⧸ Γ) (fun a : Σ k, A k => cells a.2.1) torus tag
    have hTL : (∑' a, if tl a then tMass a else 0) ≤ ENNReal.ofReal (BT*t) :=
      (tTail tl).trans (hTorTail.1.trans
        (uv_mass_mul_rate_le hBT.le (Real.exp_nonneg _) (hExp cT hcT.le hcT')))
    have hTX : (∑' a, if tx a then tMass a else 0) ≤ ENNReal.ofReal (BT*t) :=
      (tTail tx).trans (hTorTail.2.trans (uv_mass_mul_rate_le hBT.le (Real.exp_nonneg _) hST))
    have hL : (∑' a : Σ k, A k, if short a.1 a.2 then 0 else tMass a) ≤
        ENNReal.ofReal (BT*t + BT*t) := by
      as_aux_lemma =>
        refine (ENNReal.tsum_le_tsum (g := fun a =>
          (if tl a then tMass a else 0) + (if tx a then tMass a else 0))
          (fun a => ?_)).trans ?_
        · by_cases hs : short a.1 a.2
          · rw [ite_eq_left hs]
            exact bot_le
          by_cases hr : (0 : HexCoord ⧸ Γ) ∈ cells a.2.1
          swap
          · simp only [tMass, torusRoot, ite_eq_right hr, norm_zero, ENNReal.ofReal_zero, ite_self]
            exact bot_le
          rw [ite_eq_right hs]
          by_cases hh : ∀ v, (rgTorusPatternSize (a.2.1 v) : ℝ) < sizeCut
          · rw [ite_eq_left (show tl a from ⟨hh,hLong a.1 a.2 hs hr hh⟩)]
            exact le_self_add
          · rw [ite_eq_left (show tx a from by simpa only [not_forall, not_lt] using hh)]
            exact le_add_self
        · rw [ENNReal.tsum_add, ENNReal.ofReal_add (mul_nonneg hBT.le ht) (mul_nonneg hBT.le ht)]
          exact add_le_add hTL hTX
    let pl (a : Σ k, B k) := cutoff ≤ (∑ v, vacuumInputConnectingLength (refPlane a.1 a.2 v)) +
      ∑ l, momentumNorm (rgIntegerDisplacement (physicalT3NativeUVPlanarDisplacement a.2.1 a.2.2 l))
    let px (a : Σ k, B k) := ∃ v, sizeCut ≤ ((a.2.1 v).edges.card : ℝ)
    let pn (a : Σ k, B k) := ¬ Set.InjOn (QuotientAddGroup.mk' Γ)
      (physicalT3NativeUVPlanarCells a.2.1 : Set HexCoord)
    have hR : (∑' a : Σ k, B k, if shortPlane a.1 a.2 then 0 else pMass a) ≤
        ENNReal.ofReal (BP*t + BP*t + BP*t) := by
      as_aux_lemma =>
        refine (ENNReal.tsum_le_tsum (g := fun a =>
          (if pl a then pMass a else 0) + (if pn a then pMass a else 0) +
            (if px a then pMass a else 0)) (fun a => ?_)).trans ?_
        · by_cases hs : shortPlane a.1 a.2
          · rw [ite_eq_left hs]
            exact bot_le
          rw [ite_eq_right hs]
          have hComp := hPlanarComp a.1 a.2 hs
          rw [hWeight] at hComp
          rcases hComp with hz | hX | hN | hL
          · change planarRoot a = 0 at hz
            simp only [pMass, hz, norm_zero, ENNReal.ofReal_zero]
            exact bot_le
          · rw [ite_eq_left (show px a from hX)]
            exact le_add_self
          · rw [ite_eq_left (show pn a from hN)]
            exact le_add_self.trans le_self_add
          · rw [ite_eq_left (show pl a from hL)]
            exact le_self_add.trans le_self_add
        · rw [ENNReal.tsum_add, ENNReal.tsum_add,
            ENNReal.ofReal_add (by positivity : 0 ≤ BP*t + BP*t) (mul_nonneg hBP.le ht),
            ENNReal.ofReal_add (mul_nonneg hBP.le ht) (mul_nonneg hBP.le ht)]
          have hDecay := uv_mass_mul_rate_le hBP.le (Real.exp_nonneg _) (hExp cP hcP.le hcP')
          exact add_le_add (add_le_add (hPlaLong.trans hDecay) (hPlaNonEmbed.trans hDecay))
            (hPlaLarge.trans (uv_mass_mul_rate_le hBP.le (Real.exp_nonneg _) hSP))
    have hb (k : ℕ) : (∑' b : B k, pMass ⟨k,b⟩) ≠ ⊤ :=
      uv_planar_rooted_orderMass_finite D β ξ i.val f σP μP BP hσP.le hμP.le hPla' k
    have h := physicalT3_nativeUVOrderComparison_of_shortEquiv P i z D β hβ ξ hξ hT G S rfl rfl
      r hr short shortPlane e hb (BS*t) (BT*t+BT*t) (BP*t+BP*t+BP*t)
      (by positivity) (by positivity) (by positivity)
      (hM₀.trans (ENNReal.ofReal_le_ofReal hM')) hL hR
    refine ⟨(hBulk hβ ξ hξ Q i z).1,h.1,h.2.trans ?_⟩
    calc
      _ = (rgTorusVolume T : ℝ) * ((BS + (BT+BT) + (BP+BP+BP)) * t) := by ring
      _ ≤ δ := hNδ T ((le_max_right _ _).trans hN) hShape

end

end TiltedIsing.Impl.RG.Packet3
