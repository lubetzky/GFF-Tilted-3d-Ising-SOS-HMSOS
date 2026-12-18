-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedSuccessorReadouts
public import TiltedIsing.Impl.Reference.GMT17NativeHorizontalReflection
import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedSymbolReflection
import TiltedIsing.Impl.Reference.GMT17PrintedJets
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! # From reflected slow packet tests to real conserving jets -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG Filter MeasureTheory Metric Set
open scoped Topology ContDiff ComplexConjugate

private def horizontalMomentum (p : Momentum) : Momentum := (-p.1, p.2)

private theorem horizontalMomentum_involutive : Function.Involutive horizontalMomentum := by
  intro p
  simp [horizontalMomentum]

private theorem horizontalMomentum_norm (p : Momentum) : ‖horizontalMomentum p‖ = ‖p‖ := by
  simp [horizontalMomentum, Prod.norm_def]

private theorem horizontalMomentum_contDiff : ContDiff ℝ ∞ horizontalMomentum := by
  exact contDiff_fst.neg.prodMk contDiff_snd

private theorem horizontalMomentum_allowed (j : ℕ) (p : Momentum) :
    horizontalMomentum p ∈ allowedModes (j + 1) ↔ p ∈ allowedModes (j + 1) := by
  change GMT17NativeShell.cutoff (j + 1) (horizontalMomentum p) ≠ 0 ↔
    GMT17NativeShell.cutoff (j + 1) p ≠ 0
  simp [GMT17NativeShell.cutoff, TiltedIsing.Impl.RG.momentumNorm, horizontalMomentum]

/-- Conjugate and reflect each Fourier packet in a positive-shell probe.
The color signs of (B.1) belong to the ordered test response. -/
noncomputable def printedHorizontalProbe {j n : ℕ} (q : Probe (j + 1) n) :
    Probe (j + 1) n where
  color := q.color
  packet i :=
    { density := fun p => star ((q.packet i).density (horizontalMomentum p))
      smooth := Complex.conjCLE.toContinuousLinearMap.contDiff.comp
        ((q.packet i).smooth.comp horizontalMomentum_contDiff)
      supported := fun p hp => (horizontalMomentum_allowed j p).mp
        ((q.packet i).supported (fun hz => hp (by simp [hz]))) }

private theorem printedHorizontalProbe_support {j n : ℕ} (q : Probe (j + 1) n)
    {r : ℝ} (h : ∀ i, tsupport (q.packet i).density ⊆ ball 0 r) :
    ∀ i, tsupport ((printedHorizontalProbe q).packet i).density ⊆ ball 0 r := by
  intro i p hp
  have hsub : tsupport ((printedHorizontalProbe q).packet i).density ⊆
      horizontalMomentum ⁻¹' tsupport (q.packet i).density := by
    refine closure_minimal (fun y hy => subset_closure ?_)
      (isClosed_closure.preimage horizontalMomentum_contDiff.continuous)
    exact fun hz => hy (by change star ((q.packet i).density (horizontalMomentum y)) = 0; simp [hz])
  have hh := h i (hsub hp)
  simpa only [mem_ball, dist_zero_right, horizontalMomentum_norm] using hh

private def horizontalMomentumMeasurableEquiv : Momentum ≃ᵐ Momentum :=
  (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)

/-- Horizontal conjugate reflection on the free relative momenta. -/
def horizontalFreeEquiv (n : ℕ) : FreeMomenta n ≃ᵐ FreeMomenta n :=
  MeasurableEquiv.piCongrRight fun _ => horizontalMomentumMeasurableEquiv

private theorem horizontalFreeEquiv_measPreserving (n : ℕ) :
    MeasurePreserving (horizontalFreeEquiv n) := by
  change MeasurePreserving (fun p : FreeMomenta n => fun i => horizontalMomentum (p i))
  apply volume_preserving_pi
  intro i
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id _)

private theorem horizontalFreeEquiv_continuous (n : ℕ) : Continuous (horizontalFreeEquiv n) := by
  exact continuous_pi fun i => horizontalMomentum_contDiff.continuous.comp (continuous_apply i)

private theorem horizontalFreeEquiv_norm (n : ℕ) (p : FreeMomenta n) :
    ‖horizontalFreeEquiv n p‖ = ‖p‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
      change ‖horizontalMomentum (p i)‖ ≤ ‖p‖
      rw [horizontalMomentum_norm]
      exact norm_le_pi_norm p i
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
      simpa only [show (horizontalFreeEquiv n p) i = horizontalMomentum (p i) from rfl,
        horizontalMomentum_norm] using norm_le_pi_norm (horizontalFreeEquiv n p) i

private theorem horizontal_conservingMomenta {n : ℕ} (p : FreeMomenta n) (i : Fin (n + 1)) :
    conservingMomenta (horizontalFreeEquiv n p) i =
      horizontalMomentum (conservingMomenta p i) := by
  refine Fin.cases ?_ (fun _ => rfl) i
  change -(∑ i, horizontalMomentum (p i)) = horizontalMomentum (-(∑ i, p i))
  apply Prod.ext <;> simp [horizontalMomentum, Prod.fst_sum, Prod.snd_sum]

private theorem horizontal_conservingWeight {j n : ℕ} (q : Probe (j + 1) (n + 1))
    (p : FreeMomenta n) :
    conservingWeight (printedHorizontalProbe q) (horizontalFreeEquiv n p) = star (conservingWeight q p) := by
  unfold conservingWeight
  simp only [star_prod]
  apply Finset.prod_congr rfl
  intro i _
  change star ((q.packet i).density (horizontalMomentum (conservingMomenta (horizontalFreeEquiv n p) i))) =
    star ((q.packet i).density (conservingMomenta p i))
  rw [horizontal_conservingMomenta, horizontalMomentum_involutive]

private theorem horizontal_conservingPairing {j n : ℕ} (q : Probe (j + 1) (n + 1))
    (F : FreeMomenta n → ℂ) :
    star (conservingPairing (printedHorizontalProbe q) F) =
      conservingPairing q (fun p => star (F (horizontalFreeEquiv n p))) := by
  unfold conservingPairing
  rw [star_mul]
  have hc : star ((((2 * Real.pi : ℝ) : ℂ) ^ (2 * n))⁻¹) =
      ((((2 * Real.pi : ℝ) : ℂ) ^ (2 * n))⁻¹) := by simp
  rw [hc]
  rw [mul_comm (star (∫ p, F p * conservingWeight (printedHorizontalProbe q) p))]
  apply congrArg (((((2 * Real.pi : ℝ) : ℂ) ^ (2 * n))⁻¹) * ·)
  rw [← (horizontalFreeEquiv_measPreserving n).integral_comp' (f := horizontalFreeEquiv n)
    (fun p => F p * conservingWeight (printedHorizontalProbe q) p)]
  change conj (∫ p, F (horizontalFreeEquiv n p) *
      conservingWeight (printedHorizontalProbe q) (horizontalFreeEquiv n p)) = _
  rw [← integral_conj]
  simp only [horizontal_conservingWeight, map_mul, ← Complex.star_def, star_star]

/-- An action fixed by the conjugate reflection on a color sector
has the corresponding conjugate-reflection identity on its germ.
Equality of germs uses the same conserving slow-packet tests. -/
theorem printedConservingGerm_horizontal_of_probeReflection {j n : ℕ} {U : Probe (j + 1) (n + 1) → ℂ}
    {c : Fin (n + 1) → Fin 4} {F : FreeMomenta n → ℂ}
    (hF : HasConservingGerm U c F)
    (hrefl : ∀ q, q.color = c → U (printedHorizontalProbe q) = star (U q)) :
    F =ᶠ[𝓝 0] fun p => star (F (horizontalFreeEquiv n p)) := by
  apply hF.eventuallyEq
  obtain ⟨r, hr, hCont, hTest⟩ := hF
  have hMaps : MapsTo (horizontalFreeEquiv n) (ball 0 r) (ball 0 r) := by
    intro p hp
    simpa only [mem_ball, dist_zero_right, horizontalFreeEquiv_norm] using hp
  refine ⟨r, hr, continuous_star.comp_continuousOn
    (hCont.comp (horizontalFreeEquiv_continuous n).continuousOn hMaps), ?_⟩
  intro q hc hs
  have hh := hTest (printedHorizontalProbe q) hc (printedHorizontalProbe_support q hs)
  rw [hrefl q hc] at hh
  exact (by simpa only [star_star] using congrArg star hh :
    U q = star (conservingPairing (printedHorizontalProbe q) F)).trans
      (horizontal_conservingPairing q F)

/-- Reflection in the two color sectors tested by the printed jets
supplies the reality in the positive-shell causal comparison. -/
theorem printedJets_of_probeReflection {j : ℕ} {V : Action (j + 1)}
    {F : FreeMomenta 3 → ℂ} {G : FreeMomenta 1 → ℂ} {slope : ℂ}
    (hF : HasConservingGerm (V 1) id F)
    (hG : HasConservingGerm (V 0) (fun _ => 0) G)
    (hFreflect : ∀ q, q.color = id → V 1 (printedHorizontalProbe q) = star (V 1 q))
    (hGreflect : ∀ q, q.color = (fun _ => 0) → V 0 (printedHorizontalProbe q) = star (V 0 q))
    (hderiv : HasDerivAt (fun x : ℝ => (2 : ℂ)⁻¹ * G (horizontal x)) slope 0) :
    Jets (j + 1) V (F 0).re slope.im := by
  have h₁ := printedConservingGerm_horizontal_of_probeReflection hF hFreflect
  have h₂ := printedConservingGerm_horizontal_of_probeReflection hG hGreflect
  have hzero : horizontalFreeEquiv 3 (0 : FreeMomenta 3) = 0 := by
    funext i
    change horizontalMomentum 0 = 0
    simp [horizontalMomentum]
  have hFstar : star (F 0) = F 0 := by simpa only [hzero] using h₁.eq_of_nhds.symm
  have hNear : Tendsto horizontal (𝓝 0) (𝓝 0) := by
    simpa only [horizontal_zero] using (continuous_horizontal.continuousAt (x := 0)).tendsto
  have hGstar : (fun x : ℝ => G (horizontal (-x))) =ᶠ[𝓝 0]
      fun x => star (G (horizontal x)) := by
    filter_upwards [hNear.eventually h₂] with x hx
    have h := congrArg star hx
    have he : horizontalFreeEquiv 1 (horizontal x) = horizontal (-x) := by
      funext i
      fin_cases i
      rfl
    simpa only [Function.comp_apply, he, star_star] using h.symm
  exact printedJets_of_conservingGerm_horizontalReflection hF hG hFstar hGstar hderiv

/-- A signed horizontal reflection on the whole tested trees passes to
the actual printed successor through its signed `HasSum`. -/
theorem printedStep_horizontal_of_treeReflection {j d : ℕ} {a : ℝ} {s : ShellHistory j}
    {V : Action (j + 1)} (hV : Functional.Step a j s V)
    (q : Probe (j + 1) (2 * (d + 1)))
    (hTree : ∀ τ : GN j d,
      Functional.treeValue a j s d τ (printedHorizontalProbe q) =
        (∏ i, horizontalFieldSign (q.color i)) * star (Functional.treeValue a j s d τ q)) :
    V d (printedHorizontalProbe q) = (∏ i, horizontalFieldSign (q.color i)) * star (V d q) := by
  have H := (hV.2 d q).star.mul_left (∏ i, horizontalFieldSign (q.color i))
  exact (hV.2 d (printedHorizontalProbe q)).unique (H.congr_fun hTree)

/-- Reflection of the actual signed trees on the ordered quartic and
diagonal packets supplies the two raw-reality clauses of the gate. -/
theorem printedRawReadouts_real_of_treeReflection (D : InfraredShellData)
    {a : ℝ} {j : ℕ} {s : ShellHistory (j + 1)} {V : Action (j + 2)}
    (hV : Functional.Step a (j + 1) s V) (K : JetKernel chartCellFermi)
    {κ b t : ℝ} (hκ : 0 < κ) (hb : 0 < b) (ht : 0 < t) (hK : K.FiniteAt κ b t)
    (hform : ∀ (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))),
      K.lowForm (2 * d) (preparedParentCellProbe D q) =
        printedPreparedFibreFactor (2 * (d + 1)) *
          ∑ γ : Fin (2 * (d + 1)) → Fin 4, V d (preparedParentChargeProbe q γ))
    (hTree : ∀ d ≤ 1, ∀ (q : Probe (j + 2) (2 * (d + 1))) (τ : GN (j + 1) d),
      Functional.treeValue a (j + 1) s d τ (printedHorizontalProbe q) =
        (∏ i, horizontalFieldSign (q.color i)) * star (Functional.treeValue a (j + 1) s d τ q)) :
    (K.localReadout t).quartic.im = 0 ∧
      ((K.localReadout t).slope 0 0 + (K.localReadout t).slope 0 1).re = 0 := by
  obtain ⟨F, hF, _⟩ := printedQuartic_germ_of_chargeForm D hV K hκ.le hb ht hK (hform 1)
  obtain ⟨G, hG, hDeriv⟩ := printedQuadratic_germ_of_chargeForm D hV K hκ hb ht hK (hform 0)
  have hQ (q : Probe (j + 2) 4) (hc : q.color = id) :
      V 1 (printedHorizontalProbe q) = star (V 1 q) := by
    have h := printedStep_horizontal_of_treeReflection (d := 1) hV q (hTree 1 le_rfl q)
    have hSign : (∏ i : Fin 4, horizontalFieldSign i) = 1 := by
      norm_num [Fin.prod_univ_four, horizontalFieldSign]
    simpa only [hc, id_eq, hSign, one_mul] using h
  have hS (q : Probe (j + 2) 2) (hc : q.color = fun _ => 0) :
      V 0 (printedHorizontalProbe q) = star (V 0 q) := by
    have h := printedStep_horizontal_of_treeReflection (d := 0) hV q (hTree 0 (by decide) q)
    have hSign : (∏ _ : Fin (2 * (0 + 1)), horizontalFieldSign 0) = 1 := by
      simp [horizontalFieldSign]
    simpa only [hc, hSign, one_mul] using h
  exact (printedJets_exists_iff_rawReadouts_real D hV K hκ hb ht hK hform).mp
    ⟨_, _, printedJets_of_probeReflection hF hG hQ hS hDeriv⟩

end TiltedIsing.Impl.Reference.GMT17Printed
