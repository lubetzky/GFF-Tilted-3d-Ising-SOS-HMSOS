-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioEquicontinuity

/-! # Continuation of the signed auxiliary-period kinetic limit -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem tendsto_sectionLimits_of_curry
    {I J : Type*} {l : Filter I} {m : Filter J} [m.NeBot]
    {F : I × J → ℂ} {G : I → ℂ} {g : ℂ}
    (hF : Tendsto F (l.curry m) (𝓝 g))
    (hG : ∀ᶠ x in l, Tendsto (fun y => F (x,y)) m (𝓝 (G x))) :
    Tendsto G l (𝓝 g) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hHalf : ∀ᶠ x in l, ∀ᶠ y in m, dist (F (x,y)) g < ε/2 :=
    eventually_curry_iff.mp (Metric.tendsto_nhds.mp hF _ (half_pos hε))
  filter_upwards [hG,hHalf] with x hx hBound
  have h := le_of_tendsto (hx.dist tendsto_const_nhds) (hBound.mono fun y hy => hy.le)
  exact h.trans_lt (half_lt_self hε)

private theorem tendsto_reference_of_curry_sub
    {I J : Type*} {l : Filter I} {m : Filter J} [l.NeBot] [m.NeBot]
    (F : I × J → ℂ) (G : J → ℂ) (A : I → ℂ)
    (hF : Tendsto (fun p => F p - G p.2) (l.curry m) (𝓝 0))
    (hA : ∀ᶠ a in l, Tendsto (fun b => F (a,b)) m (𝓝 (A a))) :
    ∃ v : ℂ, Tendsto G m (𝓝 v) := by
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨inferInstance,?_⟩
  intro ε hε
  have hErr : ∀ᶠ a in l, ∀ᶠ b in m, dist (F (a,b)) (G b) < ε/4 := by
    have h := Metric.tendsto_nhds.mp hF (ε/4) (by positivity)
    simpa only [dist_eq_norm,sub_zero] using eventually_curry_iff.mp h
  obtain ⟨a,ha,hClose⟩ := (hA.and hErr).exists
  let E := {b | dist (G b) (A a) < ε/2}
  have hE : E ∈ m := by
    filter_upwards [Metric.tendsto_nhds.mp ha (ε/4) (by positivity), hClose] with b hb hc
    change dist (G b) (A a) < ε/2
    have hd := dist_triangle (G b) (F (a,b)) (A a)
    rw [dist_comm (G b) (F (a,b))] at hd
    linarith
  have hImage : G '' E ∈ m.map G := by
    change G ⁻¹' (G '' E) ∈ m
    exact mem_of_superset hE fun b hb => ⟨b,hb,rfl⟩
  refine ⟨G '' E,hImage,?_⟩
  rintro _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩
  change dist (G b) (A a) < ε/2 at hb
  change dist (G c) (A a) < ε/2 at hc
  have hd := dist_triangle (G b) (A a) (G c)
  rw [dist_comm (A a) (G c)] at hd
  linarith

/-- A common weighted error estimate continues the signed auxiliary
period limit through a second filter, with the incoming ratio allowed
to move on the smaller covariance disc. -/
theorem selectedAuxiliaryBareKinetic_periodLimit_tendsto_of_weightedVariation
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) {r : ℕ} {f : Fin (r+1) → ℕ}
    (hf : ∀ k, Even (f k)) (hp : ∀ k, 0 < f k) (β : ∀ k, Fin (f k) → Bool × Bool)
    {I : Type*} (l : Filter I) [l.NeBot] (Z : I → ℂ) (z : ℂ)
    (hz : ‖z‖ < 1/4) (hZ : Tendsto Z l (𝓝 z))
    (U : I → {B : ℝ // 0 < B} → ∀ k, VM (f k) 0)
    (V : {B : ℝ // 0 < B} → ∀ k, VM (f k) 0)
    (L : I → ℂ) (C : ℝ≥0∞) (hC : C < ⊤) :
    let BSide := {B : ℝ // 0 < B}
    let m : Filter BSide := comap Subtype.val atTop
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let price (B : BSide) {d : ℕ} (X : VM d 0) :=
      letI : Fact (0 < c/2*B.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) B.property⟩
      ∫⁻ x, referenceUV_torusSteinerWeight (c/2*B.val) 0 x ∂X.variation
    (∀ᶠ p : I × BSide in l.curry m, ∀ k, price p.2 (U p.1 p.2 k) ≤ C ∧ price p.2 (V p.2 k) ≤ C) →
    (∀ k, Tendsto (fun p : I × BSide => price p.2 (U p.1 p.2 k - V p.2 k))
      (l.curry m) (𝓝 0)) →
    (∀ᶠ a in l, Tendsto (fun B : BSide => selectedAuxiliaryBareWordKineticRead D B (Z a) β (U a B))
      m (𝓝 (L a))) →
    ∃ v : ℂ, Tendsto (fun B : BSide => selectedAuxiliaryBareWordKineticRead D B z β (V B)) m (𝓝 v) ∧
      Tendsto L l (𝓝 v) := by
  intro BSide m D c price hMass hErr hAux
  let n := l.curry m
  let B (p : I × BSide) := p.2
  let ratio (p : I × BSide) := Z p.1
  have hB : Tendsto (fun p : I × BSide => (B p).val) n atTop :=
    (tendsto_comap (f := (Subtype.val : BSide → ℝ))).comp (tendsto_snd.mono_left curry_le_prod)
  have hRatio : Tendsto ratio n (𝓝 z) := hZ.comp (tendsto_fst.mono_left curry_le_prod)
  have hGuard : ∀ᶠ p in n, ‖ratio p‖ ≤ 1/4 ∧ 1 ≤ (B p).val ∧ 2*Real.pi/c ≤ (B p).val := by
    filter_upwards [hRatio.norm.eventually (gt_mem_nhds hz),hB.eventually_ge_atTop 1,
      hB.eventually_ge_atTop (2*Real.pi/c)] with _ h₁ h₂ h₃
    exact ⟨h₁.le,h₂,h₃⟩
  have hMeasure := selectedAuxiliaryKineticTuple_sub_tendsto_of_weightedVariation P i hf hp β
    B ratio (fun p => U p.1 p.2) (fun p => V p.2) C hC
    (hGuard.mono fun p hp => ⟨hp.1.trans (by norm_num),hp.2⟩) hMass hErr
  obtain ⟨K,hK,hLipschitz⟩ := selectedAuxiliaryBareWordKineticRead_ratio_lipschitz P i hf β C hC
  let A (p : I × BSide) := selectedAuxiliaryBareWordKineticRead D (B p) (ratio p) β (V (B p))
  let F (B : BSide) := selectedAuxiliaryBareWordKineticRead D B z β (V B)
  have hSmall : ∀ᶠ p in n, ‖A p - F (B p)‖ ≤ K*‖ratio p-z‖ := by
    filter_upwards [hGuard,hMass] with p hGuardP hMassP
    let T := c/2*(B p).val
    let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) (B p).property⟩
    let : ∀ k, IsFiniteMeasure (V (B p) k).variation := fun k => ⟨by
      let : Nonempty (Slots (f k) 0) := ⟨.inl ⟨0,hp k⟩⟩
      rw [← lintegral_one]
      exact ((lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le T 0 le_rfl x).trans
        (hMassP k).2).trans_lt hC⟩
    exact hLipschitz (B p) hGuardP.2.1 hGuardP.2.2 (V (B p)) (fun k => (hMassP k).2) _ _ hGuardP.1 hz.le
  have hCov : Tendsto (fun p => A p - F (B p)) n (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hConst : Tendsto (fun _ : I × BSide => z) n (𝓝 z) := tendsto_const_nhds
    have hh := ((hRatio.sub hConst).norm).const_mul K
    simp only [sub_self,norm_zero,mul_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => norm_nonneg _) hSmall
  let : m.NeBot := by
    apply comap_neBot_iff.mpr
    intro t ht
    obtain ⟨R,hR⟩ := mem_atTop_sets.mp ht
    exact ⟨⟨max 1 R,zero_lt_one.trans_le (le_max_left _ _)⟩,hR _ (le_max_right _ _)⟩
  let read (p : I × BSide) := selectedAuxiliaryBareWordKineticRead D (B p) (ratio p) β (U p.1 p.2)
  have hSub : Tendsto (fun p => read p - F (B p)) n (𝓝 0) := by
    change Tendsto (fun p => read p - A p) n (𝓝 0) at hMeasure
    have h := hMeasure.add hCov
    rw [zero_add] at h
    apply h.congr
    intro p
    change read p - A p + (A p - F (B p)) = _
    abel
  change (∀ᶠ a in l, Tendsto (fun b => read (a,b)) m (𝓝 (L a))) at hAux
  obtain ⟨v,hFixed⟩ := @tendsto_reference_of_curry_sub I BSide l m _ _ read F L hSub hAux
  refine ⟨v,hFixed,@tendsto_sectionLimits_of_curry I BSide l m _ read L v ?_ hAux⟩
  have hFixed' := hFixed.comp (tendsto_snd.mono_left curry_le_prod : Tendsto B n m)
  have h := hSub.add hFixed'
  rw [zero_add] at h
  exact h.congr (fun p => by
    change read p - F (B p) + F (B p) = _
    exact sub_add_cancel _ _)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
