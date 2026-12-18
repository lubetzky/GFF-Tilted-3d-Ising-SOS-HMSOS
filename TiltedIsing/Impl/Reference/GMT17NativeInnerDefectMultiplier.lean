-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeInnerDefectCalculus
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed

/-! # Rescaled dressed inner-shell defect (the proof of Lemma 5.23 [`lem:reference-localization-comparison`]) -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open TiltedIsing.Impl.RG Set Filter
open scoped ContDiff Topology

private theorem gevrey_coordinate_jets {f : ℝ × ℝ → ℂ} (hf : IsGevreyTwo f) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ContDiff ℝ ∞ f ∧
      ∀ q, InnerDefectJetBound f q A B := by
  obtain ⟨hs, A, B, hA, hB, hb⟩ := hf
  exact ⟨A, B, hA, hB, hs, fun q a b =>
    (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hs.contDiffOn q
      (mem_univ q) a b).trans (hb _ _)⟩

/-- The complete rescaled transition dressing has uniform factorial-square jets. -/
theorem innerDefect_dressedJets :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ContDiff ℝ ∞ (dressed 0 z) ∧
        ∀ q, InnerDefectJetBound (dressed 0 z) q A B := by
  obtain ⟨C, R, hC, hR, hc, hcj⟩ := gevrey_coordinate_jets innerDefect_cutoffGevrey
  obtain ⟨D, S, hD, hS, hs, hsj⟩ := gevrey_coordinate_jets innerDefect_shellGevrey
  let T := 4 * R * (1 + (1 / 2 : ℝ)⁻¹ * (1 + C)) + S
  refine ⟨(3 / 2 * D) * (1 / 2 : ℝ)⁻¹, 2 * T, by positivity, by positivity, ?_⟩
  intro z hz
  let f := fun q => (cutoff 0 q : ℂ)
  let u := fun q : ℝ × ℝ => 1 + z * f q
  have hu : ContDiff ℝ ∞ u :=
    contDiff_const.add (contDiff_const.mul hc)
  have hn (q : ℝ × ℝ) : 1 / 2 ≤ ‖u q‖ := by
    have ht : ‖z * f q‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoff_range 0 q).1]
      exact (mul_le_mul_of_nonneg_left (cutoff_range 0 q).2 (norm_nonneg z)).trans
        (by simpa using hz)
    have h := norm_sub_norm_le (1 : ℂ) (-(z * f q))
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    exact (by linarith : 1 / 2 ≤ ‖1 + z * f q‖)
  have hu0 (q) : u q ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hn q))
  have hui : ContDiff ℝ ∞ (fun q => (u q)⁻¹) := hu.inv hu0
  have huz (q) : InnerDefectJetBound u q (1 + C) R := by
    intro a b
    rw [show u = fun q => 1 + z * f q from rfl,
      shellMultiPartial_add_const_mul contDiff_const hc]
    by_cases hab : a + b = 0
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      have hj := hcj q 0 0
      simp [shellMultiPartial, shellPartialXIterate, shellPartialYIterate] at hj ⊢
      exact (norm_add_le _ _).trans (by
        rw [norm_one, norm_mul]
        have h := mul_le_mul_of_nonneg_right (show ‖z‖ ≤ 1 by linarith) (norm_nonneg (f q))
        simp only [one_mul] at h
        change ‖z‖ * ‖(cutoff 0 q : ℂ)‖ ≤ ‖(cutoff 0 q : ℂ)‖ at h
        rw [Complex.norm_real, Real.norm_eq_abs] at h ⊢
        linarith)
    · rw [congrFun (shellMultiPartial_const a b 1 (by omega)) q, zero_add, norm_mul]
      exact ((mul_le_of_le_one_left (norm_nonneg _) (show ‖z‖ ≤ 1 by linarith)).trans
        (hcj q a b)).trans (by gcongr; linarith)
  have hf : ContDiff ℝ ∞ (fun q => (1 + z) * (shell 0 q : ℂ)) :=
    contDiff_const.mul hs
  have he : dressed 0 z = fun q => ((1 + z) * (shell 0 q : ℂ)) * (u q)⁻¹ := by
    funext q
    simp only [dressed, u, f, div_eq_mul_inv]
    ring
  rw [he]
  refine ⟨hf.mul hui, fun q => ?_⟩
  have h1z : ‖1 + z‖ ≤ 3 / 2 :=
    (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hfj := ((hsj q).const_mul hs (1 + z)).mono (by positivity) hS.le
    (mul_le_mul_of_nonneg_right h1z hD.le) (show S ≤ T by dsimp [T]; exact le_add_of_nonneg_left (by positivity))
  have huj := ((huz q).inv isOpen_univ (mem_univ q) hu.contDiffOn
    (fun x _ => hu0 x) (by norm_num) (by positivity) hR (hn q)).mono
      (by positivity) (by positivity) le_rfl
      (show 4 * R * (1 + (1 / 2 : ℝ)⁻¹ * (1 + C)) ≤ T by dsimp [T]; linarith)
  exact hfj.mul isOpen_univ (mem_univ q) hf.contDiffOn hui.contDiffOn
    (by positivity) (by positivity) (by positivity) huj

/-- The full transition dressing is a fixed scale-one profile at a prescribed ratio. -/
theorem innerDefect_dressed_rescale (k : ℕ) (z : ℂ) (q : ℝ × ℝ) :
    dressed k z (radius k • q) = dressed 0 z q := by
  rw [dressed, innerDefect_shell_rescale, innerDefect_cutoff_rescale, dressed]

private theorem jet_dirac {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {M : ℝ}
    (h : ∀ n x, |x| ≤ 3 → |iteratedDeriv n f x| ≤ M)
    (chirality : Bool) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => dirac chirality (f q.1, f q.2)) ∧
    ∀ q : ℝ × ℝ, ‖q‖ ≤ 3 →
      InnerDefectJetBound (fun y => dirac chirality (f y.1, f y.2)) q (2 * M) 1 := by
  let fx := fun q : ℝ × ℝ => (f q.1 : ℂ)
  let fy := fun q : ℝ × ℝ => (f q.2 : ℂ)
  let u : ℂ := if chirality then 1 else -1
  have hfx : ContDiff ℝ ∞ fx := Complex.ofRealCLM.contDiff.comp (hf.comp contDiff_fst)
  have hfy : ContDiff ℝ ∞ fy := Complex.ofRealCLM.contDiff.comp (hf.comp contDiff_snd)
  have hs₁ : ‖u‖ = 1 := by cases chirality <;> simp [u]
  have hs₂ : ‖-Complex.I‖ = 1 := by simp
  have he : (fun q : ℝ × ℝ => dirac chirality (f q.1, f q.2)) =
      fun q => u * fy q + (-Complex.I) * fx q := by
    funext q
    cases chirality <;> apply Complex.ext <;> simp [dirac, u, fx, fy, Complex.mul_re, Complex.mul_im]
  rw [he]
  refine ⟨(contDiff_const.mul hfy).add (contDiff_const.mul hfx), fun q hq => ?_⟩
  have hx : InnerDefectJetBound fx q M 1 :=
    innerDefect_coordJets hf h (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) hq
  have hy : InnerDefectJetBound fy q M 1 :=
    innerDefect_coordJets hf h (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) hq
  have hj := (hy.const_mul hfy u).add (hx.const_mul hfx (-Complex.I))
    (contDiff_const.mul hfy) (contDiff_const.mul hfx)
  simpa only [hs₁, hs₂, one_mul, two_mul] using hj

private theorem id_deriv_le (n : ℕ) (x : ℝ) (hx : |x| ≤ 3) :
    |iteratedDeriv n (id : ℝ → ℝ) x| ≤ 3 := by
  rw [iteratedDeriv_id]
  split_ifs <;> first | exact hx | norm_num

private theorem dirac_scale (c : ℝ) (chirality : Bool) (q : ℝ × ℝ) :
    dirac chirality (c • q) = (c : ℂ) * dirac chirality q := by
  cases chirality <;> apply Complex.ext <;>
    simp [dirac, Complex.mul_re, Complex.mul_im]

private theorem rescaled_denominator (r : ℝ) (chirality : Bool) (q : ℝ × ℝ) :
    dirac chirality (innerDefectSine r q.1, innerDefectSine r q.2) =
      ((r⁻¹ : ℝ) : ℂ) * dirac chirality (sineMomentum (r • q)) := by
  rw [← dirac_scale]
  rfl

private theorem rescaled_numerator (r : ℝ) (chirality : Bool) (q : ℝ × ℝ) :
    dirac chirality (innerDefectCubic r q.1, innerDefectCubic r q.2) =
      (((r ^ 3)⁻¹ : ℝ) : ℂ) *
        (dirac chirality (r • q) - dirac chirality (sineMomentum (r • q))) := by
  unfold innerDefectCubic
  generalize (r ^ 3)⁻¹ = c
  cases chirality <;> apply Complex.ext <;> simp [dirac, sineMomentum] <;> ring

/-- The Taylor-minus-sine defect divided by the shell radius has uniform
factorial-square jets in scale-one coordinates. The transition lower bound
`nativeInnerDefect_transition_lower` and `nativeInnerDefect_rescaledGevrey_false`
pin this normalization at the nonzero prescribed ratio `z = 1/2`. -/
theorem nativeInnerDefect_rescaledGevrey :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ chirality : Bool,
        let r := radius k
        let F := fun q : ℝ × ℝ => ((r⁻¹ : ℝ) : ℂ) * taylorMinusSine k z chirality (r • q)
        ContDiff ℝ ∞ F ∧
          ∀ (q : ℝ × ℝ) (a b : ℕ), ‖shellMultiPartial F (a, b) q‖ ≤
            A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨A, B, hA, hB, hD⟩ := innerDefect_dressedJets
  let δ := Real.pi / 48
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let T := 2 * (B + 1) + 4 * (1 + δ⁻¹ * 6)
  refine ⟨((A * 54) * δ⁻¹) * δ⁻¹, 4 * T, by positivity, by positivity, ?_⟩
  intro k hk z hz chirality r F
  have hr : 0 < r := innerDefect_radius_pos k
  have hr₁ : r ≤ 1 := (innerDefect_radius_le_half hk).trans (by norm_num)
  obtain ⟨hDs, hDj⟩ := hD z hz
  let L := fun q : ℝ × ℝ => dirac chirality q
  let S := fun q : ℝ × ℝ => dirac chirality (innerDefectSine r q.1, innerDefectSine r q.2)
  let N := fun q : ℝ × ℝ => dirac chirality (innerDefectCubic r q.1, innerDefectCubic r q.2)
  obtain ⟨hLs, hLj⟩ := jet_dirac contDiff_id id_deriv_le chirality
  obtain ⟨hSs, hSj⟩ := jet_dirac (innerDefectSine_smooth r)
    (fun n _ hx => innerDefectSine_deriv_le hr hr₁ hx n) chirality
  obtain ⟨hNs, hNj⟩ := jet_dirac (innerDefectCubic_smooth r)
    (fun n _ hx => innerDefectCubic_deriv_le hr hr₁ hx n) chirality
  change ContDiff ℝ ∞ L at hLs
  change ContDiff ℝ ∞ S at hSs
  change ContDiff ℝ ∞ N at hNs
  let K := innerDefectAnnulus ∩ {q | δ ≤ ‖L q‖} ∩ {q | δ ≤ ‖S q‖}
  have hK : IsClosed K := (innerDefectAnnulus_isClosed.inter
    (isClosed_le continuous_const hLs.continuous.norm)).inter
    (isClosed_le continuous_const hSs.continuous.norm)
  have hsupport {q : ℝ × ℝ} (hq : shell 0 q ≠ 0) : q ∈ K := by
    have hs : shell k (r • q) ≠ 0 := by rwa [innerDefect_shell_rescale]
    obtain ⟨hl, hs'⟩ := line_denominators k chirality (r • q) hs
    rw [dirac_scale, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm r] at hl
    have hlt : Real.pi / 6 < ‖L q‖ := lt_of_mul_lt_mul_right hl hr.le
    have hst : δ < ‖S q‖ := by
      rw [show S q = _ from rescaled_denominator r chirality q, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
      exact (lt_div_iff₀ hr).mpr hs'
    exact ⟨⟨by by_contra h; exact hq (innerDefect_shell_zero h),
      (show δ ≤ Real.pi / 6 by dsimp [δ]; linarith [Real.pi_pos]).trans hlt.le⟩, hst.le⟩
  let U := {q | L q ≠ 0} ∩ {q | S q ≠ 0}
  have hU : IsOpen U := (isOpen_ne_fun hLs.continuous continuous_const).inter
    (isOpen_ne_fun hSs.continuous continuous_const)
  have hKU {q} (hq : q ∈ K) : q ∈ U :=
    ⟨norm_pos_iff.mp (hδ.trans_le hq.1.2), norm_pos_iff.mp (hδ.trans_le hq.2)⟩
  let G := fun q => ((dressed 0 z q * (-1)) * N q * (L q)⁻¹) * (S q)⁻¹
  have hG : ContDiffOn ℝ ∞ G U :=
    (((hDs.mul contDiff_const).contDiffOn.mul hNs.contDiffOn).mul
      (hLs.contDiffOn.inv (fun _ hx => hx.1))).mul
      (hSs.contDiffOn.inv (fun _ hx => hx.2))
  have hFG {q} (hq : q ∈ U) : F q = G q := by
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hs0 : dirac chirality (sineMomentum (r • q)) ≠ 0 := by
      intro h
      exact hq.2 (by simp [S, rescaled_denominator, h])
    have hl0 : dirac chirality q ≠ 0 := hq.1
    dsimp [F, G, L, S, N]
    rw [taylorMinusSine, innerDefect_dressed_rescale, rescaled_numerator, rescaled_denominator,
      dirac_scale]
    push_cast
    field_simp [hrC, hs0, hl0]
    ring
  have hzero {q} (hq : q ∉ K) : F q = 0 := by
    have hs : shell 0 q = 0 := not_ne_iff.mp (mt hsupport hq)
    dsimp [F]
    rw [taylorMinusSine, innerDefect_dressed_rescale, dressed, hs]
    simp
  have hevent {q} (hq : q ∉ K) : F =ᶠ[𝓝 q] (fun _ => 0) := by
    filter_upwards [hK.isOpen_compl.mem_nhds hq] with x hx
    exact hzero hx
  have hlocal {q} (hq : q ∈ K) : F =ᶠ[𝓝 q] G := by
    filter_upwards [hU.mem_nhds (hKU hq)] with x hx
    exact hFG hx
  refine ⟨contDiff_iff_contDiffAt.mpr (fun q => ?_), fun q a b => ?_⟩
  · by_cases hq : q ∈ K
    · exact ((hG q (hKU hq)).contDiffAt (hU.mem_nhds (hKU hq))).congr_of_eventuallyEq (hlocal hq)
    · exact contDiff_const.contDiffAt.congr_of_eventuallyEq (hevent hq)
  · by_cases hq : q ∈ K
    · have hu := hKU hq
      have hnorm := innerDefectAnnulus_norm_le hq.1.1
      have hLJ : InnerDefectJetBound L q 6 1 := by simpa only [L, id, Prod.eta, show (2 : ℝ) * 3 = 6 by norm_num] using hLj q hnorm
      have hSJ : InnerDefectJetBound S q 6 1 := by simpa only [S, show (2 : ℝ) * 3 = 6 by norm_num] using hSj q hnorm
      have hNJ : InnerDefectJetBound N q 54 1 := by simpa only [N, show (2 : ℝ) * 27 = 54 by norm_num] using hNj q hnorm
      have hLi := (hLJ.inv hU hu hLs.contDiffOn (fun _ hx => hx.1) hδ
        (by norm_num) (by norm_num) hq.1.2).mono (by positivity) (by positivity) le_rfl
        (show 4 * 1 * (1 + δ⁻¹ * 6) ≤ T by dsimp [T]; linarith)
      have hSi := (hSJ.inv hU hu hSs.contDiffOn (fun _ hx => hx.2) hδ
        (by norm_num) (by norm_num) hq.2).mono (by positivity) (by positivity) le_rfl
        (show 4 * 1 * (1 + δ⁻¹ * 6) ≤ 2 * T by dsimp [T]; nlinarith [show 0 < δ⁻¹ by positivity])
      have hsD : ContDiff ℝ ∞ (fun q => dressed 0 z q * (-1)) := hDs.mul contDiff_const
      have hjD : InnerDefectJetBound (fun q => dressed 0 z q * (-1)) q A (B + 1) := by
        simpa only [mul_comm _ (-1 : ℂ), norm_neg, norm_one, one_mul] using
          ((hDj q).const_mul hDs (-1)).mono (by positivity) hB.le le_rfl
            (show B ≤ B + 1 by linarith)
      have hjN := hNJ.mono (by norm_num) zero_le_one le_rfl
        (show 1 ≤ B + 1 by linarith)
      have hprod := (hjD.mul hU hu hsD.contDiffOn hNs.contDiffOn hA.le (by norm_num)
        (by positivity) hjN).mono (by positivity) (by positivity) le_rfl
        (show 2 * (B + 1) ≤ T by dsimp [T]; linarith [show 0 < 4 * (1 + δ⁻¹ * 6) by positivity])
      have hh : InnerDefectJetBound G q (((A * 54) * δ⁻¹) * δ⁻¹) (2 * (2 * T)) :=
        (hprod.mul hU hu (hsD.contDiffOn.mul hNs.contDiffOn)
        (hLs.contDiffOn.inv (fun _ hx => hx.1)) (by positivity) (by positivity)
        (by positivity) hLi).mul hU hu
        ((hsD.contDiffOn.mul hNs.contDiffOn).mul (hLs.contDiffOn.inv (fun _ hx => hx.1)))
        (hSs.contDiffOn.inv (fun _ hx => hx.2)) (by positivity) (by positivity)
        (by positivity) hSi
      have hj : shellMultiPartial F (a, b) q = shellMultiPartial G (a, b) q := by
        simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
          ← infraredDirectionalJet_eq_partialY]
        exact (infraredDirectionalJet_congr (1, 0) a
          (infraredDirectionalJet_congr (0, 1) b (hlocal hq))).eq_of_nhds
      rw [hj]
      simpa only [G, show 2 * (2 * T) = 4 * T by ring] using hh a b
    · rw [innerDefect_jetBound_zero_of_eventuallyEq (hevent hq), norm_zero]
      positivity

end TiltedIsing.Impl.Reference.GMT17NativeShell
