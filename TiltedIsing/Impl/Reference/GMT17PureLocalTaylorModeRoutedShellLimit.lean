-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeContinuumRouting
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleGram
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorMomentumLimit

/-! # Absorbed propagators in the routed signed sums

At each fixed shell the actual normalized covariance factors agree with
the continuum multipliers along the routed momenta. The free lines keep
the full product compactly supported, as needed for the Riemann sums of
GMT20 Appendix B (arXiv:1904.07526).
-/

public section

open Classical Filter Topology MeasureTheory

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- A finite covariance entry contributes one (L^2) and one absorbed
shell multiplier at the actual antiperiodic momentum. -/
theorem shellCovariance_irEquiv_eq_mul_shellMultiplier
    (P : GMT20Parameters) (c0 L : ℝ) (k : ℕ) (z : ℂ)
    (m : ↥(irModes c0 L)) (w : ℤˣ) :
    P.shellCovariance c0 L k z (irEquiv c0 L (m,w)) =
      (L : ℂ)^2 * P.shellMultiplier c0 k z w (adaptedMode L m.val) := by
  unfold shellCovariance shellMultiplier modeMomentum
  rw [Equiv.symm_apply_apply, mul_div_assoc]

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The normalized factors in a routed Wick product converge to the
absorbed continuum shell evaluated on the same routes. -/
theorem tendsto_shellMultiplier_wickTreeLoopRoute
    (P : GMT20Parameters) {c0 : ℝ} (hc0 : 0 < c0) (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1)
    (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (root : V)
    (hc : (diracWickContractionGraph b w σ).Connected)
    (e : ({v : V // v ≠ root} ⊕ Fin (q+1-Fintype.card V)) ≃ Fin q)
    (charge : V → ℤ × ℤ) (m : ℝ → Fin (q+1-Fintype.card V) → ℤ × ℤ)
    (hodd : ∀ᶠ L in atTop, ∀ i, Odd (wickTreeLoopRoute b w σ root hc e charge (m L) i).1 ∧
      Odd (wickTreeLoopRoute b w σ root hc e charge (m L) i).2)
    (u : Fin (q+1-Fintype.card V) → ℝ × ℝ)
    (hm : Tendsto (fun L => doubledMomentumToAdapted L ∘ m L) atTop (𝓝 u))
    (ω : Fin q → ℤˣ) :
    Tendsto (fun L => ∏ i, P.shellMultiplier c0 k z (ω i)
      (adaptedMode L (undoubleMomentum (wickTreeLoopRoute b w σ root hc e charge (m L) i)))) atTop
      (𝓝 (∏ i, P.shellMultiplier c0 k z (ω i) (wickTreeLoopRoute b w σ root hc e 0 u i))) := by
  refine tendsto_finsetProd Finset.univ fun i _ => ?_
  exact ((P.contDiff_shellMultiplier c0 hc0 k hz (ω i)).continuous.tendsto _).comp
    (tendsto_wickTreeLoopRoute_adapted b w σ root hc e charge m hodd u hm i)

/-- The product of actual torus covariances divided by one area per
internal line has the routed shell limit. The unrestricted momentum
product vanishes whenever any proposed line is outside the infrared
mode set. -/
theorem tendsto_routedNormalizedShellProduct
    (P : GMT20Parameters) {c0 : ℝ} (hc0 : 0 < c0) (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1)
    (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (root : V)
    (hc : (diracWickContractionGraph b w σ).Connected)
    (e : ({v : V // v ≠ root} ⊕ Fin (q+1-Fintype.card V)) ≃ Fin q)
    (charge : V → ℤ × ℤ) (m : ℝ → Fin (q+1-Fintype.card V) → ℤ × ℤ)
    (hodd : ∀ᶠ L in atTop, ∀ i, Odd (wickTreeLoopRoute b w σ root hc e charge (m L) i).1 ∧
      Odd (wickTreeLoopRoute b w σ root hc e charge (m L) i).2)
    (u : Fin (q+1-Fintype.card V) → ℝ × ℝ)
    (hm : Tendsto (fun L => doubledMomentumToAdapted L ∘ m L) atTop (𝓝 u))
    (ω : Fin q → ℤˣ) :
    let p L i := undoubleMomentum (wickTreeLoopRoute b w σ root hc e charge (m L) i)
    Tendsto (fun L => if h : ∀ i, p L i ∈ irModes c0 L then
      ∏ i, P.shellCovariance c0 L k z (irEquiv c0 L (⟨p L i,h i⟩,ω i)) / (L : ℂ)^2
      else 0) atTop
      (𝓝 (∏ i, P.shellMultiplier c0 k z (ω i) (wickTreeLoopRoute b w σ root hc e 0 u i))) := by
  intro p
  refine (P.tendsto_shellMultiplier_wickTreeLoopRoute hc0 k hz b w σ root hc e
    charge m hodd u hm ω).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  split_ifs with h
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [P.shellCovariance_irEquiv_eq_mul_shellMultiplier, mul_comm ((L : ℂ)^2),
      mul_div_cancel_right₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne'))]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (P.shellMultiplier_eq_zero_of_le c0 hc0
      k z (ω i) (le_planeNorm_of_not_mem_irModes hc0 hL hi))

omit [Fintype V] [DecidableEq V] in
private theorem tendsto_wickTreeLoopIntegrand
    (P : GMT20Parameters) {c0 : ℝ} (hc0 : 0 < c0) (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1)
    {ℓ : ℕ}
    (route : (V → ℝ × ℝ) → (Fin ℓ → ℝ × ℝ) → Fin q → ℝ × ℝ)
    (hroute : ∀ i, Continuous (fun x : (V → ℝ × ℝ) × (Fin ℓ → ℝ × ℝ) => route x.1 x.2 i))
    (charge : ℝ → V → ℝ × ℝ) (chargeLimit : V → ℝ × ℝ)
    (hcharge : Tendsto charge atTop (𝓝 chargeLimit))
    (ω : Fin q → ℤˣ)
    (A : ℝ → (Fin q → ℝ × ℝ) → ℂ) (Ainf : (Fin q → ℝ × ℝ) → ℂ)
    (hconv : ∀ u p, Tendsto p atTop (𝓝 u) → Tendsto (fun L => A L (p L)) atTop (𝓝 (Ainf u)))
    (u : Fin ℓ → ℝ × ℝ)
    (p : ℝ → Fin ℓ → ℝ × ℝ) (hu : Tendsto p atTop (𝓝 u)) :
    let R (L : ℝ) := route (charge L) (p L)
    let r := route chargeLimit u
    Tendsto (fun L => A L (R L) * ∏ i, P.shellMultiplier c0 k z (ω i) (R L i))
      atTop (𝓝 (Ainf r * ∏ i, P.shellMultiplier c0 k z (ω i) (r i))) := by
  intro R r
  have hp : Tendsto (fun L => (charge L, p L)) atTop
      (𝓝 (chargeLimit, u)) := hcharge.prodMk_nhds hu
  have hline (i : Fin q) : Tendsto (fun L => R L i) atTop (𝓝 (r i)) :=
    ((hroute i).tendsto
      (chargeLimit,u)).comp hp
  have hr : Tendsto R atTop (𝓝 r) := tendsto_pi_nhds.mpr hline
  have hprod : Tendsto (fun L => ∏ i, P.shellMultiplier c0 k z (ω i) (R L i)) atTop
      (𝓝 (∏ i, P.shellMultiplier c0 k z (ω i) (r i))) := by
    refine tendsto_finsetProd Finset.univ fun i _ => ?_
    exact ((P.contDiff_shellMultiplier c0 hc0 k hz (ω i)).continuous.tendsto
      (r i)).comp (hline i)
  exact (hconv r R hr).mul hprod

/-- Fixed-graph loop integration with a remaining child weight. The
rooted route supplies the momenta in that weight and the actual absorbed
shell factors supply both compact support and a volume-independent
majorant at fixed order and scale. -/
theorem tendsto_wickTreeLoopSum_of_weight
    (P : GMT20Parameters) {c0 : ℝ} (hc0 : 0 < c0) (k : ℕ)
    {z : ℂ} (hz : ‖z‖ ≤ 1/2)
    (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (root : V)
    (hc : (diracWickContractionGraph b w σ).Connected)
    (e : ({v : V // v ≠ root} ⊕ Fin (q+1-Fintype.card V)) ≃ Fin q)
    (charge : ℝ → V → ℝ × ℝ) (chargeLimit : V → ℝ × ℝ)
    (hcharge : Tendsto charge atTop (𝓝 chargeLimit))
    (ω : Fin q → ℤˣ)
    (A : ℝ → (Fin q → ℝ × ℝ) → ℂ) (Ainf : (Fin q → ℝ × ℝ) → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ᶠ L in atTop, ∀ p, (∀ i, planeNorm (p i) < c0) → ‖A L p‖ ≤ B)
    (hconv : ∀ u p, Tendsto p atTop (𝓝 u) → Tendsto (fun L => A L (p L)) atTop (𝓝 (Ainf u))) :
    let ℓ := q+1-Fintype.card V
    let F L (u : Fin ℓ → ℝ × ℝ) :=
      let p := wickTreeLoopRoute b w σ root hc e (charge L) u
      A L p * ∏ i, P.shellMultiplier c0 k z (ω i) (p i)
    let G (u : Fin ℓ → ℝ × ℝ) :=
      let p := wickTreeLoopRoute b w σ root hc e chargeLimit u
      Ainf p * ∏ i, P.shellMultiplier c0 k z (ω i) (p i)
    Tendsto (fun L => ((2*Real.pi/L : ℝ) : ℂ)^(2*ℓ) *
      ∑ m ∈ Fintype.piFinset (fun _ : Fin ℓ => irModes c0 L),
        F L (fun j => adaptedMode L (m j))) atTop (𝓝 (∫ u, G u)) := by
  intro ℓ F G
  let M := 12 * (2 : ℝ)^k / (P.sqrtDisc * c0)
  have hM : 0 ≤ M := div_nonneg (by positivity) (mul_nonneg P.sqrtDisc_pos.le hc0.le)
  apply tendsto_antiperiodic_loopSum hc0 (mul_nonneg hB (pow_nonneg hM q)) F G
  · exact .of_forall fun L u ⟨j,hj⟩ => by
      let p := wickTreeLoopRoute b w σ root hc e (charge L) u
      have hfree : p (e (.inr j)) = u j := by
        simp only [p, wickTreeLoopRoute, Equiv.symm_apply_apply, Sum.elim_inr]
      have hzero : P.shellMultiplier c0 k z (ω (e (.inr j))) (p (e (.inr j))) = 0 := by
        rw [hfree]
        exact P.shellMultiplier_eq_zero_of_le c0 hc0 k z _ hj
      have hprod : ∏ i, P.shellMultiplier c0 k z (ω i) (p i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ _) hzero
      change A L p * _ = _
      rw [hprod, mul_zero]
  · filter_upwards [hbound] with L hL u
    let p := wickTreeLoopRoute b w σ root hc e (charge L) u
    change ‖A L p * ∏ i, P.shellMultiplier c0 k z (ω i) (p i)‖ ≤ _
    by_cases hp : ∀ i, planeNorm (p i) < c0
    · rw [norm_mul, norm_prod]
      apply mul_le_mul (hL p hp) _ (Finset.prod_nonneg fun i _ => norm_nonneg _) hB
      calc
        _ ≤ ∏ _ : Fin q, M := Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
          (fun i _ => P.norm_shellMultiplier_le_scale c0 hc0 k hz (ω i) (p i))
        _ = M^q := by simp
    · obtain ⟨i, hi⟩ := not_forall.mp hp
      have hz₀ := P.shellMultiplier_eq_zero_of_le c0 hc0 k z (ω i) (le_of_not_gt hi)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz₀, mul_zero, norm_zero]
      exact mul_nonneg hB (pow_nonneg hM q)
  · exact P.tendsto_wickTreeLoopIntegrand hc0 k (hz.trans_lt (by norm_num))
      (wickTreeLoopRoute b w σ root hc e) (continuous_wickTreeLoopRoute b w σ root hc e)
      charge chargeLimit hcharge ω A Ainf hconv

/-- Insert the real routed momenta in the finite sum. The actual shell
multipliers allow the dependent-line mode restrictions to be deleted
after the signed weight has been expressed on the allowed lines. -/
theorem routedLineSum_mul_eq_realShellSum_of_weight
    (P : GMT20Parameters) {c0 L : ℝ} (hc0 : 0 < c0) (hL : 0 < L) (k : ℕ) (z : ℂ)
    (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (root : V)
    (hc : (diracWickContractionGraph b w σ).Connected)
    (e : ({v : V // v ≠ root} ⊕ Fin (q+1-Fintype.card V)) ≃ Fin q)
    (charge : V → ℤ × ℤ)
    (η : ℂ) (W : (Fin q → Fin (irDim c0 L)) → ℂ)
    (A : (Fin q → ℤˣ) → (Fin q → ℝ × ℝ) → ℂ) :
    let ℓ := q+1-Fintype.card V
    let R := wickTreeLoopRoute b w σ root hc e charge
    let mD (m : Fin ℓ → ↥(irModes c0 L)) j := (2*(m j).val.1+1, 2*(m j).val.2+1)
    let p (m : Fin ℓ → ↥(irModes c0 L)) i := undoubleMomentum (R (mD m) i)
    (∀ m, ∀ i, Odd (R (mD m) i).1 ∧ Odd (R (mD m) i).2) →
    (∀ m (h : ∀ i, p m i ∈ irModes c0 L) ω,
      η * W (fun i => irEquiv c0 L (⟨p m i,h i⟩,ω i)) =
        A ω (fun i => adaptedMode L (p m i)) *
          ∏ i, P.shellMultiplier c0 k z (ω i) (adaptedMode L (p m i))) →
    η * routedLineSum c0 L R W = ∑ ω : Fin q → ℤˣ,
      ∑ m ∈ Fintype.piFinset (fun _ : Fin ℓ => irModes c0 L),
        let r := wickTreeLoopRoute b w σ root hc e (doubledMomentumToAdapted L ∘ charge)
          (fun j => adaptedMode L (m j))
        A ω r * ∏ i, P.shellMultiplier c0 k z (ω i) (r i) := by
  intro ℓ R mD p hodd hW
  let M := Fin ℓ → ↥(irModes c0 L)
  let ok (m : M) := ∀ i, p m i ∈ irModes c0 L
  let F (ω : Fin q → ℤˣ) (m : M) :=
    A ω (fun i => adaptedMode L (p m i)) * ∏ i, P.shellMultiplier c0 k z (ω i) (adaptedMode L (p m i))
  have hzero (ω : Fin q → ℤˣ) (m : M) (hm : ¬ok m) : F ω m = 0 := by
    obtain ⟨i,hi⟩ := not_forall.mp hm
    dsimp only [F]
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (P.shellMultiplier_eq_zero_of_le c0 hc0 k z (ω i) (le_planeNorm_of_not_mem_irModes hc0 hL hi)),
      mul_zero]
  have hfilter (ω : Fin q → ℤˣ) : (∑ m : {m : M // ok m}, F ω m.val) = ∑ m, F ω m := by
    rw [← Finset.sum_subtype (Finset.univ.filter ok) (by simp) (F ω), Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with h
    · rfl
    · exact (hzero ω m h).symm
  have hr (m : M) :
      (fun i => adaptedMode L (p m i)) =
        wickTreeLoopRoute b w σ root hc e (doubledMomentumToAdapted L ∘ charge)
          (fun j => adaptedMode L (m j).val) := by
    have he : doubledMomentumToAdapted L ∘ mD m = fun j => adaptedMode L (m j).val :=
      funext fun j => doubledMomentumToAdapted_mode L (m j).val
    funext i
    rw [← he]
    exact wickTreeLoopRoute_adapted b w σ root hc e L charge (mD m) (hodd m) i
  let modes := Fintype.piFinset (fun _ : Fin ℓ => irModes c0 L)
  let equiv : M ≃ ↥modes :=
    { toFun := fun m => ⟨fun j => (m j).val, Fintype.mem_piFinset.mpr (fun j => (m j).property)⟩
      invFun := fun m j => ⟨m.val j,Fintype.mem_piFinset.mp m.property j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ m : {m : M // ok m}, ∑ ω, F ω m.val := by
      change η * (∑ m : {m : M // ok m}, ∑ ω : Fin q → ℤˣ,
        W (fun i => irEquiv c0 L (⟨p m.val i,m.property i⟩,ω i))) = _
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ω _ => hW m.val m.property ω
    _ = ∑ ω : Fin q → ℤˣ, ∑ m : M, F ω m := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ω _ => hfilter ω
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ω _
      let J (m : Fin ℓ → ℤ × ℤ) :=
        let r := wickTreeLoopRoute b w σ root hc e (doubledMomentumToAdapted L ∘ charge)
          (fun j => adaptedMode L (m j))
        A ω r * ∏ i, P.shellMultiplier c0 k z (ω i) (r i)
      change ∑ m : M, F ω m = ∑ m ∈ modes, J m
      rw [← Finset.sum_coe_sort modes J]
      exact Fintype.sum_equiv equiv (F ω) (fun m => J m.val) (fun m => by
        change F ω m = J (fun j => (m j).val)
        exact congrArg (fun r => A ω r * ∏ i, P.shellMultiplier c0 k z (ω i) (r i)) (hr m))

/-- The routed signed sum has its continuum limit once the normalized
child factors have extensions with moving-momentum limits. Both the
independent modes and the internal chiralities are summed here. -/
theorem tendsto_routedLineSum_of_weight
    (P : GMT20Parameters) {c0 : ℝ} (hc0 : 0 < c0) (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1/2)
    (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (root : V)
    (hc : (diracWickContractionGraph b w σ).Connected)
    (e : ({v : V // v ≠ root} ⊕ Fin (q+1-Fintype.card V)) ≃ Fin q)
    (charge : ℝ → V → ℤ × ℤ) (chargeLimit : V → ℝ × ℝ)
    (hcharge : Tendsto (fun L => doubledMomentumToAdapted L ∘ charge L) atTop (𝓝 chargeLimit))
    (η : ℝ → ℂ) (W : (L : ℝ) → (Fin q → Fin (irDim c0 L)) → ℂ)
    (A : ℝ → (Fin q → ℤˣ) → (Fin q → ℝ × ℝ) → ℂ)
    (Ainf : (Fin q → ℤˣ) → (Fin q → ℝ × ℝ) → ℂ)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ᶠ L in atTop, ∀ ω p, (∀ i, planeNorm (p i) < c0) → ‖A L ω p‖ ≤ B)
    (hconv : ∀ ω u p, Tendsto p atTop (𝓝 u) → Tendsto (fun L => A L ω (p L)) atTop (𝓝 (Ainf ω u))) :
    let ℓ := q+1-Fintype.card V
    let R L := wickTreeLoopRoute b w σ root hc e (charge L)
    let mD {L : ℝ} (m : Fin ℓ → ↥(irModes c0 L)) j := (2*(m j).val.1+1, 2*(m j).val.2+1)
    let p {L : ℝ} (m : Fin ℓ → ↥(irModes c0 L)) i := undoubleMomentum (R L (mD m) i)
    (∀ᶠ L in atTop, ∀ m, (∀ j, Odd (m j).1 ∧ Odd (m j).2) →
      ∀ i, Odd (R L m i).1 ∧ Odd (R L m i).2) →
    (∀ᶠ L in atTop, ∀ m : Fin ℓ → ↥(irModes c0 L), ∀ (h : ∀ i, p m i ∈ irModes c0 L) ω,
      η L * W L (fun i => irEquiv c0 L (⟨p m i,h i⟩,ω i)) =
        A L ω (fun i => adaptedMode L (p m i)) *
          ∏ i, P.shellMultiplier c0 k z (ω i) (adaptedMode L (p m i))) →
    ∃ v, Tendsto (fun L => ((2*Real.pi/L : ℝ) : ℂ)^(2*ℓ) *
      (η L * routedLineSum c0 L (R L) (W L))) atTop (𝓝 v) := by
  intro ℓ R mD p hodd hW
  let ch (L : ℝ) := doubledMomentumToAdapted L ∘ charge L
  let F L (ω : Fin q → ℤˣ) (u : Fin ℓ → ℝ × ℝ) :=
    let r := wickTreeLoopRoute b w σ root hc e (ch L) u
    A L ω r * ∏ i, P.shellMultiplier c0 k z (ω i) (r i)
  let G (ω : Fin q → ℤˣ) (u : Fin ℓ → ℝ × ℝ) :=
    let r := wickTreeLoopRoute b w σ root hc e chargeLimit u
    Ainf ω r * ∏ i, P.shellMultiplier c0 k z (ω i) (r i)
  let S (ω : Fin q → ℤˣ) (L : ℝ) :=
    ((2*Real.pi/L : ℝ) : ℂ)^(2*ℓ) *
      ∑ m ∈ Fintype.piFinset (fun _ : Fin ℓ => irModes c0 L),
        F L ω (fun j => adaptedMode L (m j))
  have hs (ω : Fin q → ℤˣ) : Tendsto (S ω) atTop (𝓝 (∫ u, G ω u)) :=
    P.tendsto_wickTreeLoopSum_of_weight hc0 k hz b w σ root hc e ch chargeLimit hcharge ω
      (fun L => A L ω) (Ainf ω) hB (hbound.mono fun L h => h ω) (hconv ω)
  refine ⟨_, (tendsto_finsetSum Finset.univ fun ω _ => hs ω).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),hW,hodd] with L hL hWL hoddL
  change (∑ ω, S ω L) = ((2*Real.pi/L : ℝ) : ℂ)^(2*ℓ) * (η L * routedLineSum c0 L (R L) (W L))
  simp only [S, ← Finset.mul_sum]
  congr 1
  symm
  refine P.routedLineSum_mul_eq_realShellSum_of_weight hc0 hL k z b w σ root hc e (charge L)
    (η L) (W L) (A L) ?_ hWL
  intro m
  apply hoddL
  intro j
  exact ⟨⟨(m j).val.1,rfl⟩,⟨(m j).val.2,rfl⟩⟩

end TiltedIsing.Impl.Reference.GMT20Parameters
