-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSeedJointCutoff
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsAt
public import TiltedIsing.Impl.RG.SelectedFiniteWindowFlatMarkedSeedWords

/-! # One price for the positive ordered marked seed sectors -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

private theorem markedSeedGeometric_activity_lt_top (ρ : ℝ) (hρ : 0 < ρ)
    (C : ℝ≥0∞) (hC : C < ⊤) :
    let n := Fintype.card SelectedPlaneLeg
    let d := 2*(n : ℝ)*ρ
    let E (p : PlaneInputIndex) := if 0 < p.2.1 ∧ p.2.1 ≤ 2 then (ENNReal.ofReal (d^p.1))⁻¹*C else 0
    (∑' p, envelopeActivity ρ 1 0 E p) < ⊤ := by
  classical
  intro n d E
  letI : Nonempty SelectedPlaneLeg := ⟨((false,false),JetMultiIndex.zero)⟩
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card SelectedPlaneLeg)
  have hd : 0 < d := by dsimp [d]; positivity
  have hOne (f m : ℕ) (z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) :
      envelopeActivity ρ 1 0 E ⟨f,m,z⟩ ≤ ENNReal.ofReal (((2*(n : ℝ))⁻¹)^f)*C := by
    by_cases h : Even f ∧ 0 < f ∧ m ≤ 2
    · by_cases hm : 0 < m ∧ m ≤ 2
      · simp only [envelopeActivity, E, ite_eq_left h, ite_eq_left hm, pow_zero, inv_one, Real.sqrt_one,
          mul_one, one_pow, div_one]
        have hFact : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
        have hDiv : ρ^f / (m.factorial : ℝ) ≤ ρ^f := div_le_self (by positivity) hFact
        refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hDiv) le_rfl).trans ?_
        have hEq : ρ^f = ((2*(n : ℝ))⁻¹)^f * d^f := by
          rw [← mul_pow]
          congr 1
          dsimp only [d]
          rw [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
        rw [← mul_assoc,hEq,ENNReal.ofReal_mul (by positivity),mul_assoc
          (ENNReal.ofReal (((2*(n : ℝ))⁻¹)^f)),
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (pow_pos hd _)).ne' ENNReal.ofReal_ne_top, mul_one]
      · have hm₀ : ¬ 0 < m := fun h₀ => hm ⟨h₀,h.2.2⟩
        simp [envelopeActivity,E,h,hm₀]
    · simp [envelopeActivity,h]
  have hSum : (∑' p, envelopeActivity ρ 1 0 E p) ≤ ∑' f : ℕ, (2⁻¹ : ℝ≥0∞)^f * (27*C) := by
    rw [ENNReal.tsum_sigma']
    refine ENNReal.tsum_le_tsum fun f => ?_
    rw [ENNReal.tsum_sigma',tsum_eq_sum (s := Finset.range 3) (fun m hm => by
      have hm' : ¬ m ≤ 2 := by simp at hm; omega
      simp [envelopeActivity,hm'])]
    refine (Finset.sum_le_sum (g := fun _ => (2⁻¹ : ℝ≥0∞)^f * (9*C)) fun m hm => ?_).trans ?_
    · have hm₂ : m ≤ 2 := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hm
      refine (ENNReal.tsum_le_tsum (hOne f m)).trans ?_
      rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
        Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
      have hCast : ((n^f : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ)^f) := by simp
      change ((n^f : ℕ) : ℝ≥0∞) * ((3^m : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (((2*(n : ℝ))⁻¹)^f)*C)
        ≤ (2⁻¹ : ℝ≥0∞)^f * (9*C)
      have h9 : ((3^m : ℕ) : ℝ≥0∞) ≤ 9 := by
        exact_mod_cast (show (3 : ℕ)^m ≤ 9 from (Nat.pow_le_pow_right (by decide) hm₂))
      have hCount : ((n^f : ℕ) : ℝ≥0∞) * ENNReal.ofReal (((2*(n : ℝ))⁻¹)^f) = (2⁻¹ : ℝ≥0∞)^f := by
        rw [hCast,← ENNReal.ofReal_mul (by positivity),← mul_pow]
        have he : (n : ℝ)*(2*(n : ℝ))⁻¹ = 2⁻¹ := by field_simp
        rw [he,ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
          ENNReal.ofReal_ofNat]
      calc
         _ ≤ ((n^f : ℕ) : ℝ≥0∞) * 9 * (ENNReal.ofReal (((2*(n : ℝ))⁻¹)^f)*C) :=
           mul_le_mul' (mul_le_mul' le_rfl h9) le_rfl
         _ = (2⁻¹ : ℝ≥0∞)^f * (9*C) := by
           rw [mul_mul_mul_comm, hCount]
    · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      exact le_of_eq (by ring)
  refine hSum.trans_lt ?_
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two]
  finiteness

/-- All one- and two-mark seed words share one cutoff tail and a
summable activity price. The signed setwise rows remain available on
that tail to identify the prepared jets. -/
theorem selectedFiniteWindowMarkedSeedEnvelope_of_ratioPassages
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ κ d : ℝ, 0 < κ ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      let t := packet7InitialRadius D/2
      let Side := {L : ℝ // max 1 t⁻¹ ≤ L}
      let F := {f : ℕ // Even f ∧ 0 < f}
      let w (L : Side) (N : ℕ) : Window :=
        ⟨D,L.val,zero_lt_one.trans_le ((le_max_left _ _).trans L.property),N⟩
      let marked (m : ℕ) := 0 < m ∧ m ≤ 2
      let mass (ν : ℝ) (L : Side) {f m : ℕ} (u : VM f m) :=
        letI : Fact (0 < t*L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) (w L 0).pos⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (t*L.val) ν x ∂u.variation
      ∀ (Z : ℝ → ℂ) (z : ℂ), ‖z‖ ≤ 1/201 → Tendsto Z atTop (𝓝 z) →
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g 0) atTop (𝓝 (Z L))) →
      ∀ (a : Fin 3 → Bool → ℂ), ∃ (M : PlaneInputIndex → ℝ≥0∞)
        (U : Side → ℕ → SelectedPlaneWords) (V : Side → SelectedPlaneWords) (Y : SelectedPlaneWords),
        (∀ p, M p < ⊤) ∧ (∑' p, envelopeActivity ρ 1 0 M p) < ⊤ ∧
        (∀ f m β col, Even f → 0 < f → marked m →
          (∫⁻ x, referencePlanar_steinerWeight κ x ∂(Y f m β col).variation) ≤ M ⟨f,m,β,col⟩) ∧
        (∀ᶠ L : Side in atTop,
          (∀ f m β col, Even f → 0 < f → marked m → mass κ L (V L f m β col) ≤ M ⟨f,m,β,col⟩) ∧
          (∀ᶠ N : ℕ in atTop,
            (∀ f m β col, Even f → 0 < f → marked m → mass κ L (U L N f m β col) ≤ M ⟨f,m,β,col⟩) ∧
            ∀ m, marked m → ∀ col : Fin m → Fin 3,
              ∃ (k : ℤ) (top : NativeUVC3TopDilation) (n : ℕ)
                (S : ∀ f : F, (Fin f.val → Bool × Bool) → VM f.val m),
                (2 : ℝ)^k ≤ t ∧ (N : ℤ) = (n : ℤ)+k+1 ∧ 1 ≤ n ∧
                (∀ p, (packet7C3Parameters D).uvCutoff L.val ((n : ℤ)+k+1) p =
                  nativeUVC3TopCutoff (t*L.val) top n p) ∧
                let row (f : F) (β : Fin f.val → Bool × Bool) (p : ℕ × (Fin m → ℤˣ)) :=
                  finiteWindowMarkedUVRow (w L N) g top n f.property.2 (fun i χ => a (col i) (decide (χ = 1))) β p.1 p.2
                (∀ f β, (∑' p, (row f β p).variation univ) ≠ ⊤) ∧
                (∀ f β E, MeasurableSet E → HasSum (fun p => row f β p E) (S f β E)) ∧
                ∀ p : SelectedScalarInputWord, U L N p.1.val m p.2 col = finiteWindowBareMarkedVertex S p) ∧
          ∀ f m β col, Even f → 0 < f → marked m → Tendsto (fun N => VectorMeasure.etvDist
            (U L N f m β col) (V L f m β col)) atTop (𝓝 0)) ∧
        ∀ f m β col, Even f → 0 < f → marked m →
          Tendsto (fun L => mass (κ/2) L (V L f m β col - Y f m β col)) atTop (𝓝 0) := by
  classical
  let n := Fintype.card SelectedPlaneLeg
  letI : Nonempty SelectedPlaneLeg := ⟨((false,false),JetMultiIndex.zero)⟩
  let d := 2*(n : ℝ)*ρ
  have hd : 0 < d := by
    have hn : 0 < (n : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card SelectedPlaneLeg)
    dsimp [d]
    positivity
  obtain ⟨κ,δ,hκ,hδ,H⟩ := selectedFiniteWindowMarkedUVJointSeed_of_ratioPassages P d hd
  refine ⟨κ,δ,hκ,hδ,?_⟩
  intro i g hg D t Side F w marked mass Z z hz hZ hCut a
  let Tag := Σ m : {m : ℕ // marked m}, Fin m.val → Fin 3
  haveI : Finite {m : ℕ // marked m} :=
    Finite.of_injective (fun m => (⟨m.val,Nat.lt_succ_of_le m.property.2⟩ : Fin 3))
      (fun _ _ h => Subtype.ext (congrArg Fin.val h))
  letI : Fintype Tag := Fintype.ofFinite _
  choose C hC k top u v Y hk hTop hRows hY using
    fun p : Tag => H i g hg Z z hz hZ hCut p.1.property.1 (fun l χ => a (p.2 l) (decide (χ = 1)))
  let cap := ∑ p : Tag, C p
  have hCap : cap < ⊤ := ENNReal.sum_lt_top.mpr fun p _ => (hC p)
  let E (p : PlaneInputIndex) := if marked p.2.1 then (ENNReal.ofReal (d^p.1))⁻¹*cap else 0
  have hBound (p : Tag) : C p ≤ cap := Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ p)
  let bare (A : ∀ p : Tag, ∀ f : F, (Fin f.val → Bool × Bool) → VM f.val p.1.val) : SelectedPlaneWords :=
    fun f m β col => if hf : Even f ∧ 0 < f then
      if hm : marked m then finiteWindowBareMarkedVertex (A ⟨⟨m,hm⟩,col⟩) ⟨⟨f,hf⟩,β⟩ else 0 else 0
  have hBare (A : ∀ p : Tag, ∀ f : F, (Fin f.val → Bool × Bool) → VM f.val p.1.val)
      (p : Tag) (f : F) (β : Fin f.val → SelectedPlaneLeg) :
      bare A f.val p.1.val β p.2 = finiteWindowBareMarkedVertex (A p) ⟨f,β⟩ := by
    obtain ⟨⟨m,hm⟩,col⟩ := p
    obtain ⟨f,hf⟩ := f
    simp only [bare,dite_eq_left hf,dite_eq_left hm]
  have hPrice (p : Tag) (f : F) : (ENNReal.ofReal (d^f.val))⁻¹ * C p ≤
      (ENNReal.ofReal (d^f.val))⁻¹*cap := mul_le_mul' le_rfl (hBound p)
  have hEvent : ∀ᶠ L : Side in atTop, ∀ p : Tag, _ :=
    eventually_all.mpr hRows
  refine ⟨E,fun L N => bare (fun p => u p L N),fun L => bare (fun p => v p L),bare Y,?_,
    markedSeedGeometric_activity_lt_top ρ hρ cap hCap,?_,?_,?_⟩
  · rintro ⟨f,m,β,col⟩
    by_cases hm : marked m
    · simpa only [E,ite_eq_left hm] using
        ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (pow_pos hd f)).ne').lt_top hCap
    · simp [E,hm]
  · intro f m β col hf hf₀ hm
    let q : Tag := ⟨⟨m,hm⟩,col⟩
    let f' : F := ⟨f,hf,hf₀⟩
    rw [show bare Y f m β col = finiteWindowBareMarkedVertex (Y q) ⟨f',β⟩ from hBare Y q f' β]
    by_cases hβ : ∀ l, (β l).2 = JetMultiIndex.zero
    · simpa only [finiteWindowBareMarkedVertex,f',ite_eq_left hβ,E,ite_eq_left hm] using
        ((hY q f' (Prod.fst ∘ β)).1.trans (hPrice q f'))
    · simp [finiteWindowBareMarkedVertex,f',hβ]
  · filter_upwards [hEvent] with L hL
    have hN : ∀ᶠ N : ℕ in atTop, ∀ q : Tag, _ :=
      eventually_all.mpr fun q => (hL q).1
    have hLarge : ∀ᶠ N : ℕ in atTop, ∀ q : Tag, k q + 2 ≤ (N : ℤ) :=
      eventually_all.mpr fun q => tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    refine ⟨?_,?_,?_⟩
    · intro f m β col hf hf₀ hm
      let q : Tag := ⟨⟨m,hm⟩,col⟩
      let f' : F := ⟨f,hf,hf₀⟩
      rw [show bare (fun p => v p L) f m β col = finiteWindowBareMarkedVertex (v q L) ⟨f',β⟩ from hBare (fun p => v p L) q f' β]
      by_cases hβ : ∀ l, (β l).2 = JetMultiIndex.zero
      · simpa only [finiteWindowBareMarkedVertex,f',ite_eq_left hβ,E,ite_eq_left hm] using
          ((hL q).2.1 f' (Prod.fst ∘ β)).trans (hPrice q f')
      · simp [finiteWindowBareMarkedVertex,f',hβ,mass]
    · filter_upwards [hN,hLarge] with N hN hLarge
      constructor
      · intro f m β col hf hf₀ hm
        let q : Tag := ⟨⟨m,hm⟩,col⟩
        let f' : F := ⟨f,hf,hf₀⟩
        rw [show bare (fun p => u p L N) f m β col = finiteWindowBareMarkedVertex (u q L N) ⟨f',β⟩ from hBare (fun p => u p L N) q f' β]
        by_cases hβ : ∀ l, (β l).2 = JetMultiIndex.zero
        · simpa only [finiteWindowBareMarkedVertex,f',ite_eq_left hβ,E,ite_eq_left hm] using
            ((hN q).2.2 f' (Prod.fst ∘ β)).trans (hPrice q f')
        · simp [finiteWindowBareMarkedVertex,f',hβ,mass]
      · intro m hm col
        let q : Tag := ⟨⟨m,hm⟩,col⟩
        let N' := ((N : ℤ)-k q-1).toNat
        have hNlarge := hLarge q
        have hEq : (N' : ℤ) = (N : ℤ)-k q-1 := Int.toNat_of_nonneg (by linarith)
        have hN' : 1 ≤ N' := by exact_mod_cast (show (1 : ℤ) ≤ N' from by linarith)
        refine ⟨k q,top q,N',u q L N,hk q,by linarith,hN',hTop q L.val (w L N).pos N',
          (hN q).1,(hN q).2.1,?_⟩
        exact fun p => hBare (fun p => u p L N) q p.1 p.2
    · intro f m β col hf hf₀ hm
      let q : Tag := ⟨⟨m,hm⟩,col⟩
      let f' : F := ⟨f,hf,hf₀⟩
      simp_rw [show ∀ N, bare (fun p => u p L N) f m β col = finiteWindowBareMarkedVertex (u q L N) ⟨f',β⟩
          from fun N => hBare (fun p => u p L N) q f' β,
        show bare (fun p => v p L) f m β col = finiteWindowBareMarkedVertex (v q L) ⟨f',β⟩ from hBare (fun p => v p L) q f' β]
      by_cases hβ : ∀ l, (β l).2 = JetMultiIndex.zero
      · simp only [finiteWindowBareMarkedVertex,f',ite_eq_left hβ]
        letI : Nonempty (Slots f m) := ⟨.inl ⟨0,hf₀⟩⟩
        letI : Fact (0 < t*L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) (w L 0).pos⟩
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          ((hL q).2.2 f' (Prod.fst ∘ β)) (fun _ => bot_le) fun N => ?_
        rw [VectorMeasure.etvDist, ← lintegral_one]
        exact lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (t*L.val) κ hκ.le x
      · simp [finiteWindowBareMarkedVertex,f',hβ]
  · intro f m β col hf hf₀ hm
    let q : Tag := ⟨⟨m,hm⟩,col⟩
    let f' : F := ⟨f,hf,hf₀⟩
    simp_rw [show ∀ L, bare (fun p => v p L) f m β col = finiteWindowBareMarkedVertex (v q L) ⟨f',β⟩
        from fun L => hBare (fun p => v p L) q f' β,
      show bare Y f m β col = finiteWindowBareMarkedVertex (Y q) ⟨f',β⟩ from hBare Y q f' β]
    by_cases hβ : ∀ l, (β l).2 = JetMultiIndex.zero
    · simpa only [finiteWindowBareMarkedVertex,f',ite_eq_left hβ] using (hY q f' (Prod.fst ∘ β)).2
    · simpa only [finiteWindowBareMarkedVertex,f',ite_eq_right hβ,sub_self,mass,VectorMeasure.variation_zero,
        lintegral_zero_measure] using tendsto_const_nhds

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
