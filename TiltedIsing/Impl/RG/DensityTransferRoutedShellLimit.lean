-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeRoutedShellLimit
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleGram
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorMomentumLimit

/-! # Plane sampling for a routed mixed graph with line-specific shell depths -/

public section

open scoped ENNReal

open Classical Filter Topology MeasureTheory Set

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

omit [Fintype V] [DecidableEq V] in
private theorem tendsto_routedShellProduct_of_childLimit
    (P : GMT20Parameters) {c0 : ℝ} (hc0 : 0 < c0) (k : Fin q → ℕ)
    (z : Fin q → ℂ) (hz : ∀ i, ‖z i‖ < 1)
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
    Tendsto (fun L => A L (R L) * ∏ i, P.shellMultiplier c0 (k i) (z i) (ω i) (R L i))
      atTop (𝓝 (Ainf r * ∏ i, P.shellMultiplier c0 (k i) (z i) (ω i) (r i))) := by
  intro R r
  have hp : Tendsto (fun L => (charge L, p L)) atTop
      (𝓝 (chargeLimit, u)) := hcharge.prodMk_nhds hu
  have hline (i : Fin q) : Tendsto (fun L => R L i) atTop (𝓝 (r i)) :=
    ((hroute i).tendsto
      (chargeLimit,u)).comp hp
  have hr : Tendsto R atTop (𝓝 r) := tendsto_pi_nhds.mpr hline
  have hprod : Tendsto (fun L => ∏ i, P.shellMultiplier c0 (k i) (z i) (ω i) (R L i)) atTop
      (𝓝 (∏ i, P.shellMultiplier c0 (k i) (z i) (ω i) (r i))) := by
    refine tendsto_finsetProd Finset.univ fun i _ => ?_
    exact ((P.contDiff_shellMultiplier c0 hc0 (k i) (hz i) (ω i)).continuous.tendsto
      (r i)).comp (hline i)
  exact (hconv r R hr).mul hprod

private theorem norm_shellProduct_le_of_childBound
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) (k : Fin q → ℕ)
    (z : Fin q → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1 / 2)
    (ω : Fin q → ℤˣ) (p : Fin q → ℝ × ℝ)
    (A : ℂ) {B : ℝ} (hB : 0 ≤ B) (hA : (∀ i, planeNorm (p i) < c) → ‖A‖ ≤ B) :
    ‖A * ∏ i, P.shellMultiplier c (k i) (z i) (ω i) (p i)‖ ≤
      B * ∏ i : Fin q, (12 * (2 : ℝ)^(k i) / (P.sqrtDisc * c)) := by
  by_cases hp : ∀ i, planeNorm (p i) < c
  · rw [norm_mul, norm_prod]
    refine mul_le_mul (hA hp) (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) ?_)
      (Finset.prod_nonneg fun i _ => norm_nonneg _) hB
    exact fun i _ => P.norm_shellMultiplier_le_scale c hc (k i) (hz i) (ω i) (p i)
  · obtain ⟨i, hi⟩ := not_forall.mp hp
    have hLine := P.shellMultiplier_eq_zero_of_le c hc (k i) (z i) (ω i) (le_of_not_gt hi)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hLine, mul_zero, norm_zero]
    exact mul_nonneg hB (Finset.prod_nonneg fun i _ =>
      div_nonneg (by positivity) (mul_nonneg P.sqrtDisc_pos.le hc.le))

/-- The signed contribution of a fixed routed graph has a plane limit
when each absorbed line has its own shell depth and normalization ratio.
The unabsorbed child weight is evaluated at the same routed momenta. -/
theorem tendsto_wickTreeLoopSum_of_shellDepths
    (P : GMT20Parameters) {c0 : ℝ} (hc0 : 0 < c0) (k : Fin q → ℕ)
    (z : Fin q → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1/2)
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
      A L p * ∏ i, P.shellMultiplier c0 (k i) (z i) (ω i) (p i)
    let G (u : Fin ℓ → ℝ × ℝ) :=
      let p := wickTreeLoopRoute b w σ root hc e chargeLimit u
      Ainf p * ∏ i, P.shellMultiplier c0 (k i) (z i) (ω i) (p i)
    Tendsto (fun L => ((2*Real.pi/L : ℝ) : ℂ)^(2*ℓ) *
      ∑ m ∈ Fintype.piFinset (fun _ : Fin ℓ => irModes c0 L),
        F L (fun j => adaptedMode L (m j))) atTop (𝓝 (∫ u, G u)) := by
  intro ℓ F G
  let M (i : Fin q) := 12 * (2 : ℝ)^(k i) / (P.sqrtDisc * c0)
  have hM (i : Fin q) : 0 ≤ M i :=
    div_nonneg (by positivity) (mul_nonneg P.sqrtDisc_pos.le hc0.le)
  have hMajorant : 0 ≤ B * ∏ i : Fin q, M i :=
    mul_nonneg hB (Finset.prod_nonneg fun i _ => hM i)
  apply tendsto_antiperiodic_loopSum hc0 hMajorant F G
  · exact .of_forall fun L u ⟨j,hj⟩ => by
      let p := wickTreeLoopRoute b w σ root hc e (charge L) u
      have hfree : p (e (.inr j)) = u j := by
        simp only [p, wickTreeLoopRoute, Equiv.symm_apply_apply, Sum.elim_inr]
      let i := e (.inr j)
      have hzero : P.shellMultiplier c0 (k i) (z i) (ω i) (p i) = 0 := by
        change P.shellMultiplier c0 (k i) (z i) (ω i) (p (e (.inr j))) = 0
        rw [hfree]
        exact P.shellMultiplier_eq_zero_of_le c0 hc0 _ _ _ hj
      have hprod : ∏ i, P.shellMultiplier c0 (k i) (z i) (ω i) (p i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ _) hzero
      change A L p * _ = _
      rw [hprod, mul_zero]
  · filter_upwards [hbound] with L hL u
    let p := wickTreeLoopRoute b w σ root hc e (charge L) u
    exact P.norm_shellProduct_le_of_childBound hc0 k z hz ω p (A L p) hB (hL p)
  · exact P.tendsto_routedShellProduct_of_childLimit hc0 k z
      (fun i => (hz i).trans_lt (by norm_num))
      (wickTreeLoopRoute b w σ root hc e) (continuous_wickTreeLoopRoute b w σ root hc e)
      charge chargeLimit hcharge ω A Ainf hconv

/-- Express the finite Wick sum in real momenta. The absorbed
line multipliers vanish on every omitted dependent mode, with the
individual depth and normalization kept on each line. -/
theorem routedLineSum_mul_eq_realShellSum_of_shellDepths
    (P : GMT20Parameters) {c0 L : ℝ} (hc0 : 0 < c0) (hL : 0 < L) (k : Fin q → ℕ) (z : Fin q → ℂ)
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
          ∏ i, P.shellMultiplier c0 (k i) (z i) (ω i) (adaptedMode L (p m i))) →
    η * routedLineSum c0 L R W = ∑ ω : Fin q → ℤˣ,
      ∑ m ∈ Fintype.piFinset (fun _ : Fin ℓ => irModes c0 L),
        let r := wickTreeLoopRoute b w σ root hc e (doubledMomentumToAdapted L ∘ charge)
          (fun j => adaptedMode L (m j))
        A ω r * ∏ i, P.shellMultiplier c0 (k i) (z i) (ω i) (r i) := by
  intro ℓ R mD p hodd hW
  let M := Fin ℓ → ↥(irModes c0 L)
  let ok (m : M) := ∀ i, p m i ∈ irModes c0 L
  let F (ω : Fin q → ℤˣ) (m : M) :=
    A ω (fun i => adaptedMode L (p m i)) * ∏ i, P.shellMultiplier c0 (k i) (z i) (ω i) (adaptedMode L (p m i))
  have hzero (ω : Fin q → ℤˣ) (m : M) (hm : ¬ok m) : F ω m = 0 := by
    obtain ⟨i,hi⟩ := not_forall.mp hm
    dsimp only [F]
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (P.shellMultiplier_eq_zero_of_le c0 hc0 (k i) (z i) (ω i) (le_planeNorm_of_not_mem_irModes hc0 hL hi)),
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
        A ω r * ∏ i, P.shellMultiplier c0 (k i) (z i) (ω i) (r i)
      change ∑ m : M, F ω m = ∑ m ∈ modes, J m
      rw [← Finset.sum_coe_sort modes J]
      exact Fintype.sum_equiv equiv (F ω) (fun m => J m.val) (fun m => by
        change F ω m = J (fun j => (m j).val)
        exact congrArg (fun r => A ω r * ∏ i, P.shellMultiplier c0 (k i) (z i) (ω i) (r i)) (hr m))

/-- The finite signed Wick sum converges to the explicit sum of
routed continuum integrals over the internal chiralities. The input
identifies the normalized finite child weight at the allowed modes. -/
theorem tendsto_routedLineSum_of_shellDepths
    (P : GMT20Parameters) {c0 : ℝ} (hc0 : 0 < c0) (k : Fin q → ℕ)
    (z : Fin q → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1/2)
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
          ∏ i, P.shellMultiplier c0 (k i) (z i) (ω i) (adaptedMode L (p m i))) →
    let G (ω : Fin q → ℤˣ) (u : Fin ℓ → ℝ × ℝ) :=
      let r := wickTreeLoopRoute b w σ root hc e chargeLimit u
      Ainf ω r * ∏ i, P.shellMultiplier c0 (k i) (z i) (ω i) (r i)
    Tendsto (fun L => ((2*Real.pi/L : ℝ) : ℂ)^(2*ℓ) *
      (η L * routedLineSum c0 L (R L) (W L))) atTop (𝓝 (∑ ω, ∫ u, G ω u)) := by
  intro ℓ R mD p hodd hW G
  let ch (L : ℝ) := doubledMomentumToAdapted L ∘ charge L
  let F L (ω : Fin q → ℤˣ) (u : Fin ℓ → ℝ × ℝ) :=
    let r := wickTreeLoopRoute b w σ root hc e (ch L) u
    A L ω r * ∏ i, P.shellMultiplier c0 (k i) (z i) (ω i) (r i)
  let S (ω : Fin q → ℤˣ) (L : ℝ) :=
    ((2*Real.pi/L : ℝ) : ℂ)^(2*ℓ) *
      ∑ m ∈ Fintype.piFinset (fun _ : Fin ℓ => irModes c0 L),
        F L ω (fun j => adaptedMode L (m j))
  have hs (ω : Fin q → ℤˣ) : Tendsto (S ω) atTop (𝓝 (∫ u, G ω u)) :=
    P.tendsto_wickTreeLoopSum_of_shellDepths hc0 k z hz b w σ root hc e ch chargeLimit hcharge ω
      (fun L => A L ω) (Ainf ω) hB (hbound.mono fun L h => h ω) (hconv ω)
  refine (tendsto_finsetSum Finset.univ fun ω _ => hs ω).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),hW,hodd] with L hL hWL hoddL
  change (∑ ω, S ω L) = ((2*Real.pi/L : ℝ) : ℂ)^(2*ℓ) * (η L * routedLineSum c0 L (R L) (W L))
  simp only [S, ← Finset.mul_sum]
  congr 1
  symm
  refine P.routedLineSum_mul_eq_realShellSum_of_shellDepths hc0 hL k z b w σ root hc e (charge L)
    (η L) (W L) (A L) ?_ hWL
  intro m
  apply hoddL
  intro j
  exact ⟨⟨(m j).val.1,rfl⟩,⟨(m j).val.2,rfl⟩⟩

/-- A routed continuum term pays the volume of each independent shell.
The majorant retains the line-by-line shell radii on the free modes. -/
theorem integrable_and_norm_integral_routedShellProduct_le
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) (k : Fin q → ℕ)
    (z : Fin q → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1 / 2)
    (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (root : V)
    (hconn : (diracWickContractionGraph b w σ).Connected)
    (e : ({v : V // v ≠ root} ⊕ Fin (q + 1 - Fintype.card V)) ≃ Fin q)
    (charge : V → ℝ × ℝ) (ω : Fin q → ℤˣ)
    (A : (Fin q → ℝ × ℝ) → ℂ) (hA : Continuous A) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ p, (∀ i, planeNorm (p i) < c) → ‖A p‖ ≤ B) :
    let ℓ := q + 1 - Fintype.card V
    let F (u : Fin ℓ → ℝ × ℝ) :=
      let p := wickTreeLoopRoute b w σ root hconn e charge u
      A p * ∏ i, P.shellMultiplier c (k i) (z i) (ω i) (p i)
    Integrable F ∧ ‖∫ u, F u‖ ≤
      (B * ∏ i : Fin q, (12 * (2 : ℝ)^(k i) / (P.sqrtDisc * c))) *
        ∏ j : Fin ℓ, (2 * (c / (2 : ℝ)^(k (e (.inr j)))))^2 := by
  intro ℓ F
  let M (i : Fin q) := 12 * (2 : ℝ)^(k i) / (P.sqrtDisc * c)
  let r (j : Fin ℓ) := c / (2 : ℝ)^(k (e (.inr j)))
  let box : Set (Fin ℓ → ℝ × ℝ) := univ.pi (fun j => Icc (-(r j)) (r j) ×ˢ Icc (-(r j)) (r j))
  have hr (j : Fin ℓ) : 0 < r j := div_pos hc (by positivity)
  have hbox : IsCompact box :=
    isCompact_univ_pi (fun _ => isCompact_Icc.prod isCompact_Icc)
  have hVol : volume box = ∏ j : Fin ℓ, ENNReal.ofReal ((2*r j)^2) := by
    rw [show box = univ.pi (fun j => Icc (-(r j)) (r j) ×ˢ Icc (-(r j)) (r j)) from rfl,
      volume_pi_pi]
    apply Finset.prod_congr rfl
    intro j _
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      show r j - -(r j) = 2*r j by ring, pow_two,
      ENNReal.ofReal_mul (mul_nonneg (by norm_num) (hr j).le)]
  have hzero (u : Fin ℓ → ℝ × ℝ) (hu : u ∉ box) : F u = 0 := by
    have hout : ∃ j, r j ≤ planeNorm (u j) := by
      by_contra! h
      apply hu
      intro j _
      exact ⟨abs_le.mp ((abs_fst_le_planeNorm _).trans (h j).le),
        abs_le.mp ((abs_snd_le_planeNorm _).trans (h j).le)⟩
    obtain ⟨j, hj⟩ := hout
    let p := wickTreeLoopRoute b w σ root hconn e charge u
    let i := e (.inr j)
    have hi : p i = u j := by
      simp only [p, i, wickTreeLoopRoute, Equiv.symm_apply_apply, Sum.elim_inr]
    have hs : c ≤ planeNorm ((2 : ℝ)^(k i) • u j) := by
      rw [planeNorm_smul, abs_of_pos (by positivity : 0 < (2 : ℝ)^(k i)), mul_comm]
      exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^(k i))).mp hj
    have hLine : P.shellMultiplier c (k i) (z i) (ω i) (p i) = 0 := by
      rw [hi, P.shellMultiplier_scale c (k i), P.shellMultiplier_eq_zero_of_le c hc 0 _ _ hs, mul_zero]
    change A p * ∏ i, P.shellMultiplier c (k i) (z i) (ω i) (p i) = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hLine, mul_zero]
  have hCont (i : Fin q) : Continuous (fun u : Fin ℓ → ℝ × ℝ =>
      wickTreeLoopRoute b w σ root hconn e charge u i) :=
    (continuous_wickTreeLoopRoute b w σ root hconn e i).comp (continuous_const.prodMk continuous_id)
  have hF : Continuous F := by
    unfold F
    exact (hA.comp (continuous_pi hCont)).mul
      (continuous_finsetProd _ fun i _ =>
        (P.contDiff_shellMultiplier c hc (k i) ((hz i).trans_lt (by norm_num)) (ω i)).continuous.comp
          (hCont i))
  refine ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero
    (hF.continuousOn.integrableOn_compact hbox) hzero, ?_⟩
  have hVolFin : volume box < ⊤ := by
    rw [hVol]
    exact ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)
  have hNorm (u : Fin ℓ → ℝ × ℝ) : ‖F u‖ ≤ B * ∏ i : Fin q, M i := by
    let p := wickTreeLoopRoute b w σ root hconn e charge u
    exact P.norm_shellProduct_le_of_childBound hc k z hz ω p (A p) hB (hbound p)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have h := norm_setIntegral_le_of_norm_le_const (f := F) hVolFin (fun u _ => hNorm u)
  rw [Measure.real, hVol, ENNReal.toReal_prod] at h
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), M, r] using h

end TiltedIsing.Impl.Reference.GMT20Parameters
