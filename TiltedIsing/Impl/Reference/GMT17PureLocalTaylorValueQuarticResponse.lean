-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCorrectionLogResponse
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerResidual
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPlanarPrefix
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedSummation
import Mathlib.Tactic

/-! # The quadratic value and quartic readout of the ordered local branch

For these two readouts the centered mode tests already have the right
engineering dimension on the full logarithm. Subtract the averaged
irrelevant branch using its next-scale activity and retained-mode
identity. This is an internal estimate for GMT20 Appendix B.
-/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock SiteCluster TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

private theorem finiteLocalValues_taylorValueQuartic_le_of_activity (c0 : ℝ)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (k : ℕ) (hsize : 2 * Real.pi * (2 : ℝ)^k ≤ L)
    {κ ρ δ : ℝ} (hκ : 0 ≤ κ) (hρ : 1 ≤ ρ) (hδ : 0 ≤ δ)
    (I : Algebra (taylorJetDim N))
    (hI : ∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ I g ≤ ENNReal.ofReal (δ * (L/N)^2)) :
    let F := finiteLocalValues c0 L (taylorJetReadout c0 L N I)
    let B := 24 * Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) * δ
    (∀ w, (2 : ℝ)^k * ‖F.nu w‖ ≤ B) ∧ ‖F.quartic‖ ≤ B := by
  classical
  intro F B
  let J := ({(0, 0), (-1, 0), (0, -1), (-1, -1)} : Finset (ℤ × ℤ))
  let V := taylorJetReadout c0 L N I
  let D : ℝ := Fintype.card (Bool × (ℤˣ × TaylorJetOrder))
  let s := ((2 : ℝ)^k)⁻¹
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hread (U : Finset (Fin (2 * irDim c0 L))) (hU : U.Nonempty)
      (hcover : ∀ i ∈ U, ∃ m : Fin (irDim c0 L), ∃ p : Bool,
        i = phiIdx' m p ∧ ((irEquiv c0 L).symm m).1.1 ∈ J) :
      ‖((L : ℂ)^2)^U.card / (L : ℂ)^2 * (basis _).coord (U.map (phiEmb _)) V‖ ≤
        ((U.card.factorial : ℝ) * s^(2-(U.card : ℝ)/2) *
          (2 * Real.pi * 2^k / L)^0) * D * δ := by
    choose m p hm hp using fun j : Fin U.card =>
      hcover (U.orderEmbOfFin rfl j) (U.orderEmbOfFin_mem rfl j)
    exact norm_weighted_cornerTaylorReadout_le_of_activity c0 hL hN k hsize hκ hρ hδ I hI
      U hU p m hm hp 0 (fun _ _ _ => Nat.zero_le _)
  have hpair (n : ℤ × ℤ) (hnJ : n ∈ J) (w : ℤˣ) :
      ‖twoPointKernel c0 L V n w‖ ≤ 2 * s * D * δ := by
    by_cases hn : n ∈ irModes c0 L
    · let m := irEquiv c0 L (⟨n, hn⟩, w)
      rw [twoPointKernel_eq_weighted c0 V hn, norm_neg]
      have h := hread (pairSet m) (pairSet_nonempty m) (by
        intro i hi
        simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨m, false, rfl, by simpa only [m, Equiv.symm_apply_apply] using hnJ⟩
        · exact ⟨m, true, rfl, by simpa only [m, Equiv.symm_apply_apply] using hnJ⟩)
      simpa only [pairSet_card, pow_zero, mul_one, Nat.factorial_two,
        Nat.cast_ofNat, show 2-(2 : ℝ)/2 = 1 by norm_num, Real.rpow_one] using h
    · simp [twoPointKernel, hn]
      positivity
  refine ⟨?_, ?_⟩
  · intro w
    refine (mul_le_mul_of_nonneg_left (finiteLocalValues_grad_le_of_corners c0 hL V w
      (fun n hn => hpair n hn w)).1 (by positivity : 0 ≤ (2 : ℝ)^k)).trans ?_
    have hscale : (2 : ℝ)^k * s = 1 := mul_inv_cancel₀ (by positivity)
    calc
      _ = 2 * D * δ := by
        calc
          _ = ((2 : ℝ)^k*s) * (2*D*δ) := by ring
          _ = _ := by rw [hscale, one_mul]
      _ ≤ 24 * D * δ := by
        nlinarith only [show 0 ≤ D*δ by positivity]
  · by_cases h0 : ((0, 0) : ℤ × ℤ) ∈ irModes c0 L
    · let a := irEquiv c0 L (⟨(0, 0), h0⟩, 1)
      let b := irEquiv c0 L (⟨(0, 0), h0⟩, -1)
      have hab : a ≠ b := by
        intro hab
        have h := congrArg (fun x => (x.2 : ℤ)) ((irEquiv c0 L).injective hab)
        norm_num at h
      have ha : ((irEquiv c0 L).symm a).1.1 ∈ J := by simp [a, J]
      have hb : ((irEquiv c0 L).symm b).1.1 ∈ J := by simp [b, J]
      have h := hread (quadSet a b) (quadSet_nonempty a b) (by
        intro i hi
        simp only [quadSet, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact ⟨a, false, rfl, ha⟩
        · exact ⟨a, true, rfl, ha⟩
        · exact ⟨b, false, rfl, hb⟩
        · exact ⟨b, true, rfl, hb⟩)
      change ‖quarticKernel c0 L V‖ ≤ B
      rw [quarticKernel_eq_weighted c0 V h0]
      refine h.trans_eq ?_
      norm_num [quadSet_card hab, Nat.factorial]
      <;> ring
    · change ‖quarticKernel c0 L V‖ ≤ B
      simp [quarticKernel, h0]
      positivity

/-- The centered quadratic value and quartic of the averaged ordered
local branch are bounded in the scale units of the rooted activity. -/
theorem finiteLocalValues_averagedOrderedLocal_valueQuartic_le_of_activity
    (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ K : ℝ, 0 < K ∧ ∀ {L : ℝ} {N : ℕ} (hN : 0 < N) (k : ℕ),
        (2 * Real.pi / c0) * (2 : ℝ)^(k+1) ≤ L → 2 * Real.pi * (2 : ℝ)^(k+1) ≤ L →
        (2 : ℝ)^k ≤ L → L ≤ N*(Real.pi/c0) →
        (∀ n ∈ irModes c0 L, 2*|n.1| < N ∧ 2*|n.2| < N) →
        ∀ {ρ δ : ℝ}, 1 ≤ ρ → 0 ≤ δ →
        ∀ Y : Algebra (taylorJetDim N),
          (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤
            ENNReal.ofReal (δ*(L/N)^2)) →
          let F := finiteLocalValues c0 L (taylorGridAverage c0 L N (taylorJetReadout c0 L N
            (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true Y)))
          (∀ w, (2 : ℝ)^k * ‖F.nu w‖ ≤ K*δ) ∧ ‖F.quartic‖ ≤ K*δ := by
  let H := Real.pi/c0
  have hH : 0 < H := div_pos Real.pi_pos hc
  obtain ⟨κmax,hκmax,htrim⟩ := taylorJetDiameterPhysicalActivity_trimOrdered_le c0 hc H hH.le
  refine ⟨κmax,hκmax,fun κ hκ => ?_⟩
  obtain ⟨B,hB,htrim⟩ := htrim κ hκ
  let K₀ : ℝ := 24 * Fintype.card (Bool × (ℤˣ × TaylorJetOrder))
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨K₀*(1+B),by positivity,?_⟩
  intro L N hN k hcorner hsize hscale hmesh hgrid ρ δ hρ hδ Y hY F
  have hL : 0 < L := (by positivity : 0 < (2 : ℝ)^k).trans_le hscale
  let R := taylorTrimLinearOrdered (N := N) c0 L k taylorTrimLegLexRank
  let A := (taylorGridAverage c0 L N).comp (taylorJetReadout c0 L N).toLinearMap
  let p := projectPureLocalModes (lowShellModes c0 L (k+1))
  let G := (finiteLocalValues c0 L) (A Y)
  let E := (finiteLocalValues c0 L) (A (R false Y))
  have hmin := minimalModes_mem_lowShellModes_of_dyadic_size c0 hc hL (k+1) hcorner
  have he : p (A (R true Y) + A (R false Y)) = p (A Y) := by
    have h := congrArg (taylorGridAverage c0 L N)
      (retainedTaylorJetReadout_taylorTrimLinearOrdered c0 hc hL hN hgrid k taylorTrimLegLexRank Y)
    simpa only [retainedTaylorJetReadout,AlgHom.comp_apply,← projectPureLocalModes_taylorGridAverage,
      map_add,R,A,LinearMap.comp_apply,AlgHom.toLinearMap_apply,p] using h
  have hF : F = localValuesDifference G E := by
    have he' : p (A (R true Y)) = p (A Y - A (R false Y)) := by
      rw [map_sub]
      exact eq_sub_of_add_eq (by simpa only [map_add] using he)
    have h := congrArg (finiteLocalValues c0 L) he'
    rw [show p = projectPureLocalModes (lowShellModes c0 L (k+1)) from rfl,
      finiteLocalValues_projectPureLocalModes c0 _ _ hmin,
      finiteLocalValues_projectPureLocalModes c0 _ _ hmin] at h
    exact h.trans (finiteLocalValues_sub c0 L _ _)
  let ρ' := 8*ρ/7
  have hρ' : 1 ≤ ρ' := by dsimp [ρ']; linarith
  have hρeq : 7*ρ'/8 = ρ := by dsimp [ρ']; ring
  have hmesh' : (L/(2 : ℝ)^(k+1))/N ≤ H := by
    refine (div_le_div_of_nonneg_right (div_le_self hL.le (one_le_pow₀ (by norm_num)))
      (Nat.cast_nonneg N)).trans ?_
    exact (div_le_iff₀ (Nat.cast_pos.mpr hN : (0 : ℝ) < N)).mpr (by simpa only [H,mul_comm] using hmesh)
  have hrem : ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ' (R false Y) g ≤
      ENNReal.ofReal ((B*δ)*(L/N)^2) := by
    have hone : siteRescaleEven (1 : ℂ) (R false Y) = R false Y := by
      apply (monomialBasis (taylorJetDim N)).ext_elem
      intro S
      rw [repr_siteRescaleEven,one_pow,one_mul]
    intro g
    have hu := htrim k hscale taylorTrimLegLexRank hN hmesh' (ρ := ρ') (zero_le_one.trans hρ')
      1 (by norm_num) Y (δ*(L/N)^2) (by positivity)
      (fun i => by simpa only [hρeq] using hY i) g
    rw [mul_assoc]
    simpa only [inv_one,← show R false Y =
      taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false Y from rfl,hone] using hu
  have hg : (∀ w, (2 : ℝ)^k * ‖G.nu w‖ ≤ K₀*δ) ∧ ‖G.quartic‖ ≤ K₀*δ := by
    have hs := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.le_succ k)) (by positivity : 0 ≤ 2*Real.pi)).trans hsize
    have h := finiteLocalValues_taylorValueQuartic_le_of_activity c0 hL hN k hs hκ.1.le hρ hδ
      (taylorJetGridAverage N Y) (fun g => taylorJetDiameterPhysicalActivity_gridAverage_le L hN k κ ρ Y _ hY g)
    simpa only [taylorJetReadout_gridAverage c0 L hN,G,A,LinearMap.comp_apply,AlgHom.toLinearMap_apply,K₀] using h
  have hr : (∀ w, (2 : ℝ)^(k+1) * ‖E.nu w‖ ≤ K₀*(B*δ)) ∧ ‖E.quartic‖ ≤ K₀*(B*δ) := by
    have h := finiteLocalValues_taylorValueQuartic_le_of_activity c0 hL hN (k+1) hsize
      hκ.1.le hρ' (by positivity : 0 ≤ B*δ) (taylorJetGridAverage N (R false Y))
      (fun g => taylorJetDiameterPhysicalActivity_gridAverage_le L hN (k+1) κ ρ' (R false Y) _ hrem g)
    simpa only [taylorJetReadout_gridAverage c0 L hN,E,A,LinearMap.comp_apply,AlgHom.toLinearMap_apply,K₀] using h
  rw [hF]
  refine ⟨fun w => ?_,?_⟩
  · change (2 : ℝ)^k * ‖G.nu w - E.nu w‖ ≤ K₀*(1+B)*δ
    have h₁ := mul_le_mul_of_nonneg_left (norm_sub_le (G.nu w) (E.nu w))
      (by positivity : 0 ≤ (2 : ℝ)^k)
    have h₂ := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.le_succ k)) (norm_nonneg (E.nu w))).trans (hr.1 w)
    rw [mul_add] at h₁
    nlinarith only [h₁,h₂,hg.1 w]
  · exact (norm_sub_le G.quartic E.quartic).trans
      ((add_le_add hg.2 hr.2).trans_eq (by ring))

private theorem taylorJetDiameterPhysicalActivity_sub_scalar_eq
    (L : ℝ) (N k : ℕ) (κ ρ : ℝ) (Y : Algebra (taylorJetDim N))
    (c : ℂ) (g : Fin (2*taylorJetDim N)) :
    taylorJetDiameterPhysicalActivity L N k κ ρ
      (Y - algebraMap ℂ (Algebra (taylorJetDim N)) c) g =
        taylorJetDiameterPhysicalActivity L N k κ ρ Y g := by
  classical
  unfold taylorJetDiameterPhysicalActivity rootedJetActivity
  refine Finset.sum_congr rfl fun S hS => ?_
  have hz : (monomialBasis (taylorJetDim N)).repr (algebraMap ℂ (Algebra (taylorJetDim N)) c) S = 0 := by
    have he : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨g,(Finset.mem_filter.mp hS).2⟩
    rw [Algebra.algebraMap_eq_smul_one,map_smul,Finsupp.smul_apply,← monomialBasis_empty,
      Module.Basis.repr_self,Finsupp.single_eq_of_ne he,smul_zero]
  simp only [map_sub,Finsupp.sub_apply,hz,sub_zero]

/-- At fixed scale the actual anchored value and quartic differ by a
vanishing quantity from the corresponding centered correction-free
readouts. The coupling interval is common to every scale. -/
theorem taylorActualAnchoredValueQuartic_sub_correctionFree_tendsto_zero_of_earlierLocalLimits
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a → ∀ k : ℕ,
      (∀ j ≤ k, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
        ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      let F L := P.taylorActualAnchoredShellReadout c0 t L (limitGridSize c0 L) k
      let F' L :=
        let N := limitGridSize c0 L
        let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
          (P.shellCovariance c0 L k (P.pureLocalScalarRatio c0 t k))
        let V := siteLogSum C (P.taylorCorrectionFreePrefix c0 t L N k +
          ((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N)
        let U := V - algebraMap ℂ (Algebra (taylorJetDim N)) ((monomialBasis (taylorJetDim N)).coord ∅ V)
        finiteLocalValues c0 L (taylorGridAverage c0 L N (taylorJetReadout c0 L N
          (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true U)))
      (∀ w, Tendsto (fun L => (F L).nu w - (F' L).nu w) atTop (𝓝 0)) ∧
        Tendsto (fun L => (F L).quartic - (F' L).quartic) atTop (𝓝 0) := by
  obtain ⟨κ,ρ,a,hκ,hρ,ha,hresponse⟩ := P.taylorActualLog_sub_correctionFree_eventually_small_of_earlierLocalLimits c0 hc
  obtain ⟨κmax,hκmax,hread⟩ := finiteLocalValues_averagedOrderedLocal_valueQuartic_le_of_activity c0 hc
  let b := min κ κmax
  have hb : 0 < b := lt_min hκ hκmax
  obtain ⟨K,hK,hread⟩ := hread b ⟨hb,min_le_right _ _⟩
  refine ⟨a,ha,?_⟩
  intro t ht k hl F F'
  have hevent (η : ℝ) (hη : 0 < η) : ∀ᶠ L : ℝ in atTop,
      (∀ w, ‖(F L).nu w - (F' L).nu w‖ < η) ∧ ‖(F L).quartic - (F' L).quartic‖ < η := by
    let v := η/(2*K)
    have hv : 0 < v := by dsimp [v]; positivity
    have hvη : K*v < η := by
      have he : K*v = η/2 := by dsimp [v]; field_simp
      rw [he]
      exact half_lt_self hη
    filter_upwards [hresponse t ht k hl v hv, eventually_limitGridSize_admissible hc k,
      eventually_ge_atTop ((2*Real.pi/c0)*(2 : ℝ)^(k+1)),
      eventually_ge_atTop (2*Real.pi*(2 : ℝ)^(k+1))] with L hmass hgrid hcorner hsize
    obtain ⟨_,hscale,hN,hmesh,hgrid,_⟩ := hgrid
    let N := limitGridSize c0 L
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k (P.pureLocalScalarRatio c0 t k))
    let Z := siteLogSum C (P.taylorActualPrefixInput c0 t L N k)
    let Z' := siteLogSum C (P.taylorCorrectionFreePrefix c0 t L N k +
      ((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N)
    let m := monomialBasis (taylorJetDim N)
    let strip (X : Algebra (taylorJetDim N)) := X - algebraMap ℂ (Algebra (taylorJetDim N)) (m.coord ∅ X)
    let Y := strip Z - strip Z'
    have he : Y = strip (Z-Z') := by simp only [Y,strip,map_sub]; abel
    have hY g : taylorJetDiameterPhysicalActivity L N k b ρ Y g ≤ ENNReal.ofReal (v*(L/N)^2) := by
      rw [he]
      dsimp only [strip]
      rw [taylorJetDiameterPhysicalActivity_sub_scalar_eq]
      exact (physicalActivity_mono_spatial L N k (min_le_left _ _) ρ _ g).trans (hmass g)
    have hgrid' n (hn : n ∈ irModes c0 L) : 2 * |n.1| < N ∧ 2 * |n.2| < N := by
      obtain ⟨h₁,h₂⟩ := hgrid n hn
      exact ⟨by linarith [abs_nonneg n.1],by linarith [abs_nonneg n.2]⟩
    let p := (taylorGridAverage c0 L N).comp ((taylorJetReadout c0 L N).toLinearMap.comp
      (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true))
    have hEq : localValuesDifference (F L) (F' L) = finiteLocalValues c0 L (p Y) := by
      change localValuesDifference (finiteLocalValues c0 L (p (strip Z)))
        (finiteLocalValues c0 L (p (strip Z'))) = _
      rw [← finiteLocalValues_sub, ← map_sub]
    have hbound : (∀ w, (2 : ℝ)^k * ‖(localValuesDifference (F L) (F' L)).nu w‖ ≤ K*v) ∧
        ‖(localValuesDifference (F L) (F' L)).quartic‖ ≤ K*v := by
      rw [hEq]
      exact hread hN k hcorner hsize hscale hmesh hgrid' hρ hv.le Y hY
    refine ⟨fun w => ?_, hbound.2.trans_lt hvη⟩
    exact ((le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans
      (hbound.1 w)).trans_lt hvη
  refine ⟨fun w => ?_,?_⟩
  · rw [Metric.tendsto_nhds]
    intro η hη
    simpa only [dist_zero_right] using (hevent η hη).mono (fun _ h => h.1 w)
  · rw [Metric.tendsto_nhds]
    intro η hη
    simpa only [dist_zero_right] using (hevent η hη).mono (fun _ h => h.2)

end TiltedIsing.Impl.Reference.GMT20Parameters
