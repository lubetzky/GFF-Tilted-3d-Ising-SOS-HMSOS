-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyCompactOrdinaryCharts
public import TiltedIsing.Impl.RG.TorusFirstStepBulkLimit
public import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Rows
public import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import Mathlib.Tactic

/-! # The compact ordinary torus Taylor and footprint estimates -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Classical Filter Dimers Lozenge Grassmann Transfer
open scoped ENNReal Topology

private theorem compactNatCard_quotientHexVertex (T : RGTorusShape) :
    Nat.card (QuotientHexVertex (rgPeriodLattice T.basis)) =
      2 * Nat.card (HexCoord ⧸ rgPeriodLattice T.basis) := by
  change Nat.card ((HexCoord ⧸ rgPeriodLattice T.basis) × Bool) = _
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]

private theorem compactDiv_le_two_mul_of_half_le {den : ℝ≥0∞}
    (h : ENNReal.ofReal (1/2) ≤ den) (a : ℝ≥0∞) : a / den ≤ 2*a := by
  refine (ENNReal.div_le_div_left h a).trans_eq ?_
  rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 1/2)]
  norm_num [mul_comm]

/-- The compact chart estimates give a common source radius and rooted
footprint reserve on the quantitative exterior cutoff. The scalar estimate
charges volume only for the interaction contribution. Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]. -/
theorem generalFamilyCompactTorusTaylor_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (K₀ : Set NormalizedLiquidWeight) (hK₀ : IsCompact K₀)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap) :
    let cut := generalFamilyPressureCutoff c dcap hc hdcap
    ∃ (a η ρ₀ K b : ℝ) (M : ℝ≥0∞),
      0 < a ∧ 0 < η ∧ 0 < ρ₀ ∧ 0 < K ∧ 0 < b ∧ 0 < M ∧ M ≠ ⊤ ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
        ∀ w ∈ K₀, ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        ∀ (ρ : ℝ), 0 ≤ ρ → ρ ≤ ρ₀ →
        ∀ (F : Finset (RGTorusEdgeOrbit T)) (d : ℕ)
          (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
        let cutoff := cut w.toLiquidHoneycombWeights
        let base := torusFirstTreesInputBaseScalar (F := F) D β ξ hT cutoff.cutoff.weights y
        let δ := ENNReal.ofReal (K * Real.exp (-b * Real.rpow β (2/5)))
        let N := Nat.card (HexCoord ⧸ rgPeriodLattice T.basis)
        (∀ root, torusFirstTreesActualMarkedTaylorMass cutoff y c a ρ out base root ≤
          M * (δ + ENNReal.ofReal ρ) ∧
          torusFirstTreesActualMarkedTaylorMass cutoff y c a ρ out base root ≠ ⊤) ∧
        (torusFirstTreesActualConstantTaylorMass cutoff y c ρ out base ≤
          M * (δ * N + ENNReal.ofReal ρ * F.card)) ∧
        ∀ root, torusFirstTreesFullFootprintRootedMass cutoff y c (2*a) η ρ out base root ≤
          M * (δ + ENNReal.ofReal ρ) := by
  intro cut
  obtain ⟨p,r,rRow,G,ρ₁,L,Kt,Kf,hp,hr,hrRow,hG,hρ₁,hL,hKt,hKf,_,hrow,hcharts⟩ :=
    generalFamilyCompactOrdinaryCharts_of_externalInputs family K₀ hK₀ hparity hexistence c dcap hc hdcap
  let v := p/32
  have hv : 0 < v := by dsimp [v]; positivity
  let s := min (r/4) (min rRow (p/384))
  have hs : 0 < s := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let ε := r/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hq : 2*s + ε ≤ r := by
    have := min_le_left (r/4) (min rRow (p/384))
    dsimp [s, ε]
    linarith
  let η := p / 64
  have hη : 0 < η := by dsimp [η]; positivity
  have hsv : v + 6*s + η ≤ p/16 := by
    have : s ≤ p/384 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp [v, η]
    linarith
  obtain ⟨H, hH, hprof⟩ := torusFirstTrees_pinProfile_uniform_row ε hε
  let e := 2 * (Real.exp (2*η) * (L^2 * Real.exp (12*s))) * Real.exp (2*v)
  have he : 0 < e := by
    have : 0 < L := zero_lt_one.trans_le hL
    dsimp [e]
    positivity
  let ρ₀ := min (min ρ₁ 1) (v / (48*G*e))
  have hρ₀ : 0 < ρ₀ := lt_min (lt_min hρ₁ zero_lt_one) (by positivity)
  let K := Kt + Kf
  have hK : 0 < K := add_pos hKt hKf
  let b := min family.c₀ ((3*p/32)*family.c₀)
  have hb : 0 < b := lt_min family.c₀_pos (mul_pos (by positivity : 0 < 3*p/32) family.c₀_pos)
  let A := 2 * (1+2*H) * (1+3*ENNReal.ofReal e)
  let M := A + 4 + 4*ENNReal.ofReal e
  have hA : A ≠ ⊤ := by
    dsimp [A]
    finiteness
  have hM : M ≠ ⊤ := by
    dsimp [M]
    finiteness
  have hMpos : 0 < M := by
    exact (by norm_num : (0:ℝ≥0∞) < 4).trans_le
      (le_add_right (self_le_add_left (a := (4:ℝ≥0∞)) A))
  have hdecay : Tendsto (fun β : ℝ => K * Real.exp (-b * Real.rpow β (2/5))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/5)).const_mul_atTop hb)).const_mul K
    change Tendsto (fun β => K * Real.exp (-(b * Real.rpow β (2/5)))) atTop (𝓝 (K*0)) at h
    simpa only [mul_zero, neg_mul] using h
  have htiny := (tendsto_order.mp hdecay).2 _ (show 0 < v/(16*G) by positivity)
  refine ⟨s/2, η, ρ₀, K, b, M, by positivity, hη, hρ₀, hK, hb, hMpos, hM, ?_⟩
  filter_upwards [hcharts, htiny, eventually_ge_atTop (1:ℝ)] with β hcharts htiny hβ₁
  intro D hβ
  obtain ⟨N₀, hN₀⟩ := hcharts hβ
  refine ⟨N₀, ?_⟩
  intro ξ hξ T hT hN w hw y hy0 hy1 hy2 ρ hρ hρmax
  let vWeight := w.toLiquidHoneycombWeights
  let cutoff := cut vWeight
  let Γ := rgPeriodLattice T.basis
  let V := QuotientHexVertex Γ
  letI finiteV : Finite V := T.quotient_finite
  letI fintypeV : Fintype V := Fintype.ofFinite _
  let δr := K * Real.exp (-b * Real.rpow β (2/5))
  have hδr : 0 ≤ δr := by dsimp [δr]; positivity
  have hρA : ρ ≤ ρ₁ := hρmax.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρone : ρ ≤ 1 := hρmax.trans ((min_le_left _ _).trans (min_le_right _ _))
  let sat (_ : RGTorusEdgeOrbit T) := (ρ : ℂ)
  obtain ⟨Cg, u, W, B, hgram, fatChart, hdet, ho, hrates⟩ :=
    hN₀ ξ hξ T hT hN w hw y hy0 hy1 hy2 sat
      (fun _ => by simpa [sat, Complex.norm_real, abs_of_nonneg hρ] using hρA)
      (2*s + ε) (by positivity) hq
  let Q := Classical.choice (propFermionInputCoefficientSplitting D β hβ ξ hξ)
  intro F d out cutoffAtWeight base δ N
  let f := Real.exp (2*η) * (L^2 * Real.exp (12*s))
  have hf : 0 ≤ f := by dsimp [f]; positivity
  let E := (ENNReal.ofReal (Real.exp (2*η)) * ENNReal.ofReal (L^2 * Real.exp (12*s))) *
    ENNReal.ofReal (2*ρ) * ENNReal.ofReal (Real.exp (2*v))
  have hE : E = ENNReal.ofReal (e*ρ) := by
    dsimp only [E]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    change ENNReal.ofReal f * ENNReal.ofReal (2*ρ) * ENNReal.ofReal (Real.exp (2*v)) = _
    rw [← ENNReal.ofReal_mul hf, ← ENNReal.ofReal_mul (by positivity : 0 ≤ f * (2*ρ))]
    congr 1
    dsimp [e, f]
    ring
  let den := 1 - 4 * (ENNReal.ofReal G * (δ + 3*E) / ENNReal.ofReal v)
  have hsub : 4 * (G * (δr + 3*(e*ρ)) / v) ≤ 1/2 := by
    have hd : δr * (16*G) ≤ v := (le_div_iff₀ (by positivity)).mp htiny.le
    have hr : ρ * (48*G*e) ≤ v :=
      (le_div_iff₀ (by positivity)).mp (hρmax.trans (min_le_right _ _))
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hv).2
    calc
      _ = (δr * (16*G) + ρ * (48*G*e))/4 := by ring
      _ ≤ _ := by linarith
  have hden : ENNReal.ofReal (1/2) ≤ den := by
    have hid : ENNReal.ofReal (4 * (G * (δr + 3*(e*ρ)) / v)) =
        4 * (ENNReal.ofReal G * (δ + 3*E) / ENNReal.ofReal v) := by
      rw [hE, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
        ENNReal.ofReal_div_of_pos hv, ENNReal.ofReal_mul hG.le,
        ENNReal.ofReal_add hδr (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
      norm_num [δ, δr]
    dsimp only [den]
    rw [← hid, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hrootfinite : (δ+3*E)/den ≠ ⊤ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (compactDiv_le_two_mul_of_half_le hden _) (lt_top_iff_ne_top.mpr ?_)
    rw [hE]
    dsimp only [δ]
    finiteness
  have hsRow : s ≤ rRow := (min_le_right _ _).trans (min_le_left _ _)
  have hrow' (x : V) : (∑' z, 2 * torusFirstTreesStencilEdge Γ (2*s)
      (torusFirstStepActualFastPhysicalValue cutoff.cutoff y) x z) ≤ ENNReal.ofReal G :=
    hrow w hw T y s hs.le hsRow x
  have hprofile (x : V) : (∑' z : V, ENNReal.ofReal
      (Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ z.1 x.1))) ≤ H := by
    simpa only [torusFirstTrees_quotientEdgeCost_comm Γ _ x.1] using hprof T x
  have hseries := torusFirstTrees_chartSeries_le_of_rootedRates (F := F) D β hβ ξ hξ hT Q cutoff fatChart
    y hy0 hy1 hy2 s η ε c ρ L v hs.le hη.le hε.le hc.le hρ hρone hL hv out Cg u (ENNReal.ofReal G) δ H hH
    hrow' hprofile hrootfinite hdet W B hgram ho
  have hcombined := hseries (by
    intro x
    obtain ⟨ht, hf⟩ := hrates x
    have hsum := add_le_add ht hf
    have hpow : Real.rpow β (2/5) ≤ Real.sqrt β := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hβ₁ (by norm_num)
    have hfat : b * Real.rpow β (2/5) ≤ (3*p/32)*D.fatSize β := by
      calc
        _ ≤ ((3*p/32)*family.c₀) * Real.rpow β (2/5) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (by linarith) _)
        _ ≤ (3*p/32)*D.fatSize β := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hpow family.c₀_pos.le).trans
              ((mul_le_mul_of_nonneg_right (family.c₀_bound β hβ) (Real.sqrt_nonneg _)).trans
                (D.fatSize_lower β hβ))) (by positivity)
    have hdec : Kt * Real.exp (-family.c₀ * Real.rpow β (2/5)) +
        Kf * Real.exp (-(3*p/32)*D.fatSize β) ≤ δr := by
      dsimp only [δr, K]
      rw [add_mul]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
            (Real.rpow_nonneg (by linarith) _))) hKt.le
      · exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by simpa only [neg_mul] using neg_le_neg hfat)) hKf.le
    refine le_trans ?_ (le_trans hsum ?_)
    · rw [← ENNReal.tsum_add]
      apply ENNReal.tsum_le_tsum
      intro P
      split_ifs with hx
      · rw [add_mul]
        have hexp : TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (v+6*s+η))
            (rgTorusPatternSupport P) ≤
            TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (p/16)) (rgTorusPatternSupport P) := by
          rw [firstTreeExpWeight_ofReal _ (by positivity), firstTreeExpWeight_ofReal _ (by positivity)]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right hsv (Nat.cast_nonneg _)))
        exact add_le_add (mul_le_mul_of_nonneg_left hexp bot_le)
          (mul_le_mul_of_nonneg_left hexp bot_le)
      · simp
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hdec)
  have hE' : E = ENNReal.ofReal e * ENNReal.ofReal ρ := hE.trans (ENNReal.ofReal_mul he.le)
  have hsmall : δ + 3*E ≤ (1+3*ENNReal.ofReal e) * (δ+ENNReal.ofReal ρ) := by
    rw [hE', mul_add, add_mul, add_mul, one_mul, one_mul, ← mul_assoc (3 : ℝ≥0∞)]
    exact add_le_add le_self_add le_add_self
  have hrootBound : (δ + 3*E)/den * (1+2*H) ≤ M * (δ + ENNReal.ofReal ρ) := by
    refine le_trans (mul_le_mul_of_nonneg_right (compactDiv_le_two_mul_of_half_le hden _) bot_le) ?_
    calc
      _ ≤ (2 * ((1+3*ENNReal.ofReal e) * (δ+ENNReal.ofReal ρ))) * (1+2*H) := by gcongr
      _ = A * (δ+ENNReal.ofReal ρ) := by dsimp [A]; ac_rfl
      _ ≤ M * (δ+ENNReal.ofReal ρ) := by gcongr; exact (le_self_add.trans le_self_add)
  refine ⟨?_, ?_, ?_⟩
  · intro root
    obtain ⟨hr, hfinite⟩ := hcombined.1 root
    exact ⟨hr.trans hrootBound, hfinite⟩
  · have hcard : Fintype.card V = 2 * N := (Nat.card_eq_fintype_card (α := V)).symm.trans
      (compactNatCard_quotientHexVertex T)
    refine hcombined.2.1.trans ((compactDiv_le_two_mul_of_half_le hden _).trans ?_)
    change 2 * ((Fintype.card V : ℝ≥0∞) * δ + (F.card : ℝ≥0∞) * (2*E)) ≤ _
    rw [hcard, hE']
    push_cast
    have h4 : (4:ℝ≥0∞) ≤ M := le_add_right le_add_self
    have h4e : 4 * ENNReal.ofReal e ≤ M := le_add_self
    calc
      _ = 4 * (δ*N) + (4*ENNReal.ofReal e) * (ENNReal.ofReal ρ * F.card) := by ring
      _ ≤ _ := by rw [mul_add]; gcongr
  · intro root
    rw [show 2*(s/2) = s by ring]
    exact (hcombined.2.2 root).trans ((mul_le_mul_of_nonneg_left le_add_self bot_le).trans hrootBound)

/-- The compact ordinary torus conclusion and fixed-root planar comparison
on the pressure-selected cutoff, with one source disc and one size threshold
for all weights. Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]. -/
theorem generalFamilyCompactTorusFirstStep_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (K₀ : Set NormalizedLiquidWeight) (hK₀ : IsCompact K₀)
    (c : {x : ℝ // 0 < x}) (dcap : ℝ) (hdcap : 0 < dcap) :
    let cutOf := generalFamilyPressureCutoff c.val dcap c.property hdcap
    ∃ (a η ρ₀ K b : ℝ) (M : ℝ≥0∞),
      0 < a ∧ 0 < η ∧ 0 < ρ₀ ∧ 0 < K ∧ 0 < b ∧ 0 < M ∧ M ≠ ⊤ ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
        (∀ ξ ∈ D.parameterRange, ∀ w ∈ K₀, ∀ z : HexCoord,
          TorusFirstStepBulkLimitAt D β ξ (cutOf w.toLiquidHoneycombWeights) c.val a ρ₀ z) ∧
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
        ∀ w ∈ K₀, ∀ (y : Fin 3 → ℂ) (hy : y 0 = 1), ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        ∀ (ρ : ℝ), 0 ≤ ρ → ρ ≤ ρ₀ →
          let cut := cutOf w.toLiquidHoneycombWeights
          let δ := ENNReal.ofReal (K * Real.exp (-b * Real.rpow β (2/5)))
          (∀ (F : Finset (RGTorusEdgeOrbit T)) (d : ℕ)
            (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
            TorusFirstStepFiniteConclusion D β hβ ξ hξ hT cut y hy c.val a ρ M δ (F := F) out) ∧
          ∀ (F : Finset (RGTorusEdgeOrbit T)) (d : ℕ)
            (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
            (root : QuotientHexVertex (rgPeriodLattice T.basis)),
            let base (p : TorusFirstTreesInput T F) :=
              torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
                torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y p
            torusFirstTreesFullFootprintRootedMass cut y c.val (2*a) η ρ out base root ≤
              M * (δ + ENNReal.ofReal ρ) := by
  intro cutOf
  obtain ⟨a,η,ρ₀,K,b,M,ha,hη,hρ₀,hK,hb,hM,hMfin,hh⟩ :=
    generalFamilyCompactTorusTaylor_of_externalInputs family K₀ hK₀ hparity hexistence
      c.val dcap c.property hdcap
  refine ⟨a,η,ρ₀,K,b,M,ha,hη,hρ₀,hK,hb,hM,hMfin,?_⟩
  filter_upwards [hh] with β hβest
  intro D hβ
  obtain ⟨N,hN⟩ := hβest hβ
  let δ := ENNReal.ofReal (K * Real.exp (-b * Real.rpow β (2/5)))
  have hδ : δ ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨N,?_,?_⟩
  · intro ξ hξ w hw z
    let cut := cutOf w.toLiquidHoneycombWeights
    have hprofile : cut.profile = firstParametersProfile := rfl
    let B := M * (δ + ENNReal.ofReal ρ₀)
    have hB : B ≠ ⊤ := by dsimp [B]; finiteness
    refine torusFirstStep_bulkLimitAt_of_reserved D β hβ ξ hξ cut hprofile c.val a η ρ₀
      ha hη B hB ⟨N,?_⟩
    intro T hT hsize y hy₀ hy₁ hy₂ ρ hρ hρmax d out base root
    have hseries := hN ξ hξ T hT hsize w hw y hy₀ hy₁ hy₂ ρ hρ hρmax
    have hraw := (hseries Finset.univ d out).2.2 root
    have hcharge : M * (δ + ENNReal.ofReal ρ) ≤ B := by
      dsimp only [B]
      gcongr
    refine (le_trans ?_ hcharge)
    simpa only [base,torusFirstTreesFullFootprintRootedMass,
      torusFirstTrees_patchInputSign_actualCoordinate_norm] using hraw
  · intro ξ hξ T hT hsize w hw y hy hy₁ hy₂ ρ hρ hρmax cut
    have hseries := hN ξ hξ T hT hsize w hw y hy hy₁ hy₂ ρ hρ hρmax
    have hsep' : 6*cut.cutoff.d.1 <
        ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖ :=
      (witnessFirstStepQuantitativeCutoffFamily_spec c.val dcap c.property hdcap
        β ξ T w.toLiquidHoneycombWeights y).2.2.2
    refine ⟨fun F d out => ?_, fun F d out root => ?_⟩
    · refine torusFirstStep_finiteConclusion_of_nodeEstimates D β hβ ξ hξ hT cut y hy hy₁ hy₂
        c.val a ρ c.property ha.le hρ hsep' M δ hMfin hδ F out ?_
      exact ⟨(hseries F d out).1,(hseries F d out).2.1⟩
    · have hraw := (hseries F d out).2.2 root
      simpa only [torusFirstTreesFullFootprintRootedMass,
        torusFirstTrees_patchInputSign_actualCoordinate_norm] using hraw

end TiltedIsing.Impl.RG.Weak51

