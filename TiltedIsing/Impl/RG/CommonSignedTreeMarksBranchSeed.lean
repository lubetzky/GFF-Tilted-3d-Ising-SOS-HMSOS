-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksCanonicalPretrim

import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart
import Mathlib.Tactic

/-! # The actual fresh branching addresses through the fixed sine trim -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- A fresh covariance insertion in one old-unit branching component,
with its outgoing field normalization and an actual compatible mark. -/
@[expose] noncomputable def KernelChart.sineFreshBranchRoot
    (D : KernelChart) {j r : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (dg : JetKernelOneStepPairingData D.p) (s : ℝ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (a : Fin (r + 2) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)
    (u : (i : Fin (r + 2)) → sineAddressComponents (a i)) (i : WickMarkedRootIndex d.family) :
    JetKernel D.p :=
  wickMarkedRoot (D.oldUnitPair H) dg s (1 + KernelChart.z H) d.family d.mask
    (fun j => D.sineInputComponent H R (a j) (u j)) i

/-- Sum the fresh line and entry marks at a positive branching vertex
over actual child addresses, retained selections and colors. The
ordinary initial-tagged activity remains present in the restricted sum. -/
theorem KernelChart.sineFreshBranchPretrimMass_sum_of_splitBudget [JetSamplingKernel] :
    ∀ {κ : ℝ}, 0 ≤ κ → ∀ (D : KernelChart) {j : ℕ}
        (H : Hist (j + 1)) (R : KernelRoots D.p),
        ∀ {dg : JetKernelOneStepPairingData D.p} {s c₁ cΓ radius b η : ℝ}
            (S : JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ))
            (_hS : S.HasDisplacementBound radius) (_hT : T.HasDisplacementBound radius)
            (_hr : 0 < radius) (_hη : 0 < η)
            (_hs : s = infraredScale D.shell (j + 1)) (_hb : 0 < b)
            (_hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤),
        let F (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
            (l m : JetLeg) (a b : Option (Fin 2)) (x : Pt) :=
          ‖sineWickCovariance G a b (l, x) (m, 0)‖ *
            jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
        let f (l : JetLeg) (a : Option (Fin 2)) := a.elim 1 (fun _ => radius) * s ^ l.2.order
        (∀ l m a b, Summable (F (D.oldUnitPair H).value l m a b) ∧
          (∑' x, F (D.oldUnitPair H).value l m a b x) ≤ (c₁ / s) * f l a * f m b) →
        (∀ l m a b, Summable (F dg.value l m a b) ∧
          (∑' x, F dg.value l m a b x) ≤ ((η * c₁) / s) * f l a * f m b) →
        let ζ := 1 + KernelChart.z H
        let lam := 2 * (c₁ / cΓ)
        let τ := Real.sqrt ((5 / 4) * cΓ) / b
        ζ ≠ 0 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * τ ≤ 1 →
        let Q := ((R.insert (D.oldLocal H)).insert ((D.kin (j + 1) (KernelChart.z H)).smul (-1))).insert
          ((jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize ζ⁻¹)
        let I := Unit ⊕ Unit ⊕ Unit ⊕ R.Ix
        let B := (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → I)
        let F (a : I) := ∑ u : sineAddressComponents a, D.sineInputActivity H R a u κ b s radius
        ∀ x m : ℝ, 0 ≤ x → 0 ≤ m → lam * x ≤ 1 →
          (∑' i, F i) ≤ ENNReal.ofReal x →
          (∑' i : {i : I // Q.initialR i = true}, F i.val) ≤ ENNReal.ofReal m →
        let W (z : B) := ∑ u : (i : Fin (z.1 + 2)) → sineAddressComponents (z.2.2 i),
          ∑ i : WickMarkedRootIndex z.2.1.family,
            (wickJoinedReweight (D.sineFreshBranchRoot H R dg s z.2.1 z.2.2 u i) κ s).pretrimNorm κ b s
        (∑' z, W z) ≤ ENNReal.ofReal (500 * η * lam * x ^ 2) ∧
          (∑' z : {z : B // (Q.contract (D.oldUnitPair H)).initialR (.inr (.inr z)) = true}, W z.val) ≤
            ENNReal.ofReal (500 * η * lam * x * m) := by
  intro κ hκ D j H R dg s c₁ cΓ radius b η S T hS hT hr hη hs hb hR G f hline hdline
    ζ lam τ hζ hreserve Q I B F x m hx hm hsmall hF htag W
  let k := 1 / Real.sqrt (2 * ‖ζ‖)
  have hlam : 0 ≤ lam := by dsimp only [lam]; positivity [S.line_pos, S.gram_pos]
  let L (z : B) (u : (i : Fin (z.1 + 2)) → sineAddressComponents (z.2.2 i)) : ℝ :=
    sineBranchWeight z.2.1 k τ lam * ∏ i, ∑ a,
      if jetKernelOneStepWordColorMask (z.2.1.color i) a then
        sineBranchDegreeWeight b s (z.2.1.degree i + 2) *
          D.sineInputChargedSlice H R (z.2.2 i) (u i) κ s radius a
      else 0
  let P (z : B) : ENNReal := ∑ u, ENNReal.ofReal (L z u)
  have hWP (z : B) : W z ≤ ENNReal.ofReal (250 * η) * P z := by
    unfold W P
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 250) hη.le)]
    exact D.sineComponent_markedCanonicalPretrim_le_of_joined hκ H R S T hS hT hr hη hs hb hR hline hdline z.2.1 z.2.2 u ζ hζ
  have htuple (r : ℕ) (a : Fin (r + 2) → I) :
      (∑' d, P ⟨r, d, a⟩) ≤
        ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
          lam ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹) * ∏ i, F (a i) := by
    let J i := sineAddressComponents (a i)
    let A (i : Fin (r + 2)) (u : J i) (n : ℕ) (l : Fin n → JetLeg) :=
      D.sineInputChargedSlice H R (a i) u κ s radius l
    let E r := ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
      lam ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹)
    have hU (i : Fin (r + 2)) (u : J i) :
        wickSineLabelActivity b s (A i u) = D.sineInputActivity H R (a i) u κ b s radius := rfl
    have hfin (u : (i : Fin (r + 2)) → J i) (i : Fin (r + 2)) :
        wickSineLabelActivity b s (A i (u i)) < ⊤ := by
      rw [hU]
      exact (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ (u i))).trans_lt
        ((ENNReal.le_tsum (a i)).trans_lt (hF.trans_lt ENNReal.ofReal_lt_top))
    calc
      _ = ∑ u : (i : Fin (r + 2)) → J i, ∑' d : JetKernelOneStepColorDatum (r + 2),
          ENNReal.ofReal (L ⟨r, d, a⟩ u) := by
        unfold P
        simpa only [tsum_fintype (f := fun u : (i : Fin (r + 2)) → J i => _)] using
          (ENNReal.tsum_comm (f := fun (d : JetKernelOneStepColorDatum (r + 2))
            (u : (i : Fin (r + 2)) → J i) => ENNReal.ofReal (L ⟨r, d, a⟩ u)))
      _ ≤ ∑ u : (i : Fin (r + 2)) → J i, E r * ∏ i, wickSineLabelActivity b s (A i (u i)) := by
        apply Finset.sum_le_sum
        intro u _
        have hh := sineBranch_count_le_of_labelActivities (r := r + 2) (by omega)
          k τ lam b s (by dsimp only [k]; positivity) (by dsimp only [τ]; positivity) hlam
          hb S.scale_pos hreserve (fun i => A i (u i))
          (fun i _ l => D.sineInputChargedSlice_nonneg H R _ _ κ s radius hr.le l) (hfin u)
        simpa only [show r + 2 - 1 = r + 1 by omega, E, one_div, inv_pow] using hh
      _ = _ := by
        simp_rw [hU]
        rw [← Finset.mul_sum, ← Fintype.prod_sum
          (fun i (v : J i) => D.sineInputActivity H R (a i) v κ b s radius)]
  obtain ⟨hp, hpt⟩ := Q.branchSeries_le_of_tuple_mass (D.oldUnitPair H) F lam x m hlam hx hm hsmall hF htag P htuple
  constructor
  · refine (ENNReal.tsum_le_tsum hWP).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right hp _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 250) hη.le)]
    congr 1
    ring
  · refine (ENNReal.tsum_le_tsum (fun z : {z : B // (Q.contract (D.oldUnitPair H)).initialR
      (.inr (.inr z)) = true} => hWP z.val)).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right hpt _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 250) hη.le)]
    congr 1
    ring

/-- A finite bound on the incoming pre-trim mass of marked terms
controls their actual sine remainder and their signed local readout.
The fixed sampler and the sine slope correction are both applied to
each alternating kernel before the norms are summed. -/
theorem KernelChart.markedFamilies_readout_and_sineRem_of_pretrim
    (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 1 ≤ b → ∀ j : ℕ,
        @JetSamplingKernel.Valid D.sampler D.shell (j + 1) →
        ∀ {I : Type} (K : I → JetKernel D.p) (m : ℝ),
        let s := infraredScale D.shell j
        let t := infraredScale D.shell (j + 1)
        (∑' i, (wickJoinedReweight (K i) κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal m →
        (∑' i, (K i).normAt κ b t) ≤ ENNReal.ofReal m ∧
        (∑' i, ENNReal.ofReal ‖jetFlowLocalEncode ((K i).localReadout t)‖) ≤ ENNReal.ofReal (C * m) ∧
        (∑' i, wickJoinedNormAt (D.rem (j + 1) (K i)) κ b t) ≤ ENNReal.ofReal (C * m) := by
  obtain ⟨cap, hcap, htrim⟩ := D.sineRem_joinedNormAt_le_joinedPretrim_of_finiteAt hD
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨A, hA, htrim⟩ := htrim κ hκ hκcap
  obtain ⟨L, hL, hread⟩ := jetLocalReadout_norm_bound κ hκ
  let C := max A L
  have hC : 0 < C := hA.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro b hb j hvalid I K m s t hmass
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  let U (i : I) := (wickJoinedReweight (K i) κ s).pretrimNorm κ b s
  have hn (i : I) : (K i).normAt κ b t ≤ U i :=
    (wickNormAt_le_joinedNormAt _ _ _ _ hκ.le ht.le).trans
      (by rw [show t = s / 2 from infraredScale_succ D.shell j]
          exact wickJoinedNormAt_half_le_reweight_pretrim _ _ _ _ hκ.le hs)
  have hf i : U i < ⊤ := (ENNReal.le_tsum i).trans_lt (hmass.trans_lt ENNReal.ofReal_lt_top)
  have hsum (F : I → ENNReal) (hF : ∀ i, F i ≤ ENNReal.ofReal C * U i) :
      (∑' i, F i) ≤ ENNReal.ofReal (C * m) := by
    refine (ENNReal.tsum_le_tsum hF).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hC.le]
    exact mul_le_mul_right hmass _
  refine ⟨(ENNReal.tsum_le_tsum hn).trans hmass, hsum _ ?_, hsum _ ?_⟩
  · intro i
    refine (ENNReal.ofReal_le_ofReal (jetPropagatorMark_encode_norm_le _)).trans
      ((hread D.p (K i) b t hb ht ((hn i).trans_lt (hf i))).trans ?_)
    have hb' : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
    have hcoef : L * b⁻¹ ^ 2 ≤ C := (mul_le_of_le_one_right hL.le
      (pow_le_one₀ (by positivity) hb')).trans (le_max_right _ _)
    exact mul_le_mul (ENNReal.ofReal_le_ofReal hcoef) (hn i) (by positivity) (by positivity)
  · intro i
    exact (htrim b hb j hvalid (K i) (hf i)).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)

end TiltedIsing.Impl.RG.Packet3
