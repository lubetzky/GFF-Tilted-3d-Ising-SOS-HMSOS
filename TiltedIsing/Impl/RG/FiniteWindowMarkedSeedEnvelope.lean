-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSeedJointCutoff
public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceEnvelope
import Mathlib.Tactic
public import TiltedIsing.Impl.RG.SelectedFiniteWindowFlatMarkedSeedWords
public import TiltedIsing.Impl.RG.RouteBReferencePlaneSeed
public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
import TiltedIsing.Impl.RG.RouteBSelectedBoundedSourceSeedIdentity
import TiltedIsing.Impl.RG.RouteBReferencePinnedEveryTop
import TiltedIsing.Impl.Reference.JointStepGuards

/-! # Joint UV tables for bounded orders of ordered marks -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 Packet3

-- This is the geometric field-degree sum in the marked seed envelope,
-- with the finite colour count taken through the prescribed source order.
private theorem markedSeedGeometricActivity_lt_top (cap : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (C : ℝ≥0∞) (hC : C < ⊤) :
    let n := Fintype.card SelectedPlaneLeg
    let d := 2*(n : ℝ)*ρ
    let E (p : PlaneInputIndex) := if 0 < p.2.1 ∧ p.2.1 ≤ cap then (ENNReal.ofReal (d^p.1))⁻¹*C else 0
    (∑' p, packet9MarkedEnvelopeActivity cap ρ 1 0 E p) < ⊤ := by
  classical
  intro n d E
  letI : Nonempty SelectedPlaneLeg := ⟨((false,false),JetMultiIndex.zero)⟩
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card SelectedPlaneLeg)
  have hd : 0 < d := by dsimp [d]; positivity
  have hOne (f m : ℕ) (z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) :
      packet9MarkedEnvelopeActivity cap ρ 1 0 E ⟨f,m,z⟩ ≤ ENNReal.ofReal (((2*(n : ℝ))⁻¹)^f)*C := by
    by_cases h : Even f ∧ 0 < f ∧ m ≤ cap
    · by_cases hm : 0 < m ∧ m ≤ cap
      · simp only [packet9MarkedEnvelopeActivity, E, ite_eq_left h, ite_eq_left hm, pow_zero, inv_one, Real.sqrt_one,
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
        simp [packet9MarkedEnvelopeActivity, E, h, hm₀]
    · simp [packet9MarkedEnvelopeActivity,h]
  have hSum : (∑' p, packet9MarkedEnvelopeActivity cap ρ 1 0 E p) ≤ ∑' f : ℕ, (2⁻¹ : ℝ≥0∞)^f * ((cap + 1 : ℝ≥0∞) * ((3 : ℝ≥0∞)^cap * C)) := by
    rw [ENNReal.tsum_sigma']
    refine ENNReal.tsum_le_tsum fun f => ?_
    rw [ENNReal.tsum_sigma',tsum_eq_sum (s := Finset.range (cap + 1)) (fun m hm => by
      have hm' : ¬ m ≤ cap := by simp at hm; omega
      simp [packet9MarkedEnvelopeActivity,hm'])]
    refine (Finset.sum_le_sum (g := fun _ => (2⁻¹ : ℝ≥0∞)^f * ((3 : ℝ≥0∞)^cap * C)) fun m hm => ?_).trans ?_
    · have hmCap : m ≤ cap := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hm
      refine (ENNReal.tsum_le_tsum (hOne f m)).trans ?_
      rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
        Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
      have hCast : ((n^f : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ)^f) := by simp
      change ((n^f : ℕ) : ℝ≥0∞) * ((3^m : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (((2*(n : ℝ))⁻¹)^f)*C)
        ≤ (2⁻¹ : ℝ≥0∞)^f * ((3 : ℝ≥0∞)^cap * C)
      have hColourCount : ((3^m : ℕ) : ℝ≥0∞) ≤ (3 : ℝ≥0∞)^cap := by
        exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hmCap)
      have hCount : ((n^f : ℕ) : ℝ≥0∞) * ENNReal.ofReal (((2*(n : ℝ))⁻¹)^f) = (2⁻¹ : ℝ≥0∞)^f := by
        rw [hCast,← ENNReal.ofReal_mul (by positivity),← mul_pow]
        have he : (n : ℝ)*(2*(n : ℝ))⁻¹ = 2⁻¹ := by field_simp
        rw [he,ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
          ENNReal.ofReal_ofNat]
      calc
         _ ≤ ((n^f : ℕ) : ℝ≥0∞) * (3 : ℝ≥0∞)^cap * (ENNReal.ofReal (((2*(n : ℝ))⁻¹)^f)*C) :=
           mul_le_mul' (mul_le_mul' le_rfl hColourCount) le_rfl
         _ = (2⁻¹ : ℝ≥0∞)^f * ((3 : ℝ≥0∞)^cap * C) := by
           rw [mul_mul_mul_comm, hCount]
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      exact le_of_eq (by ring)
  refine hSum.trans_lt ?_
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two]
  finiteness

/-- For any fixed cap on source degree, the positive marked UV words share one
cutoff tail and one summable activity price. The field weight and coupling
radius are chosen before the cap. The signed setwise rows retain the
ordered source colours. The pinned orders identify that same plane table
with the prepared receiver seed. -/
theorem packet9SelectedMarkedSeedEnvelopeWithPinnedPlane_of_ratioPassages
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
      let mass (ν : ℝ) (L : Side) {f m : ℕ} (u : VM f m) :=
        letI : Fact (0 < t*L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) (w L 0).pos⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (t*L.val) ν x ∂u.variation
      ∀ (Z : ℝ → ℂ) (z : ℂ), ‖z‖ ≤ 1/201 → Tendsto Z atTop (𝓝 z) →
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g 0) atTop (𝓝 (Z L))) →
      ∀ (cap : ℕ) (a : Fin 3 → Bool → ℂ),
        let marked (m : ℕ) := 0 < m ∧ m ≤ cap
        ∃ (M : PlaneInputIndex → ℝ≥0∞)
        (U : Side → ℕ → SelectedPlaneWords) (V : Side → SelectedPlaneWords) (Y : SelectedPlaneWords),
        (∀ p, M p < ⊤) ∧ (∑' p, packet9MarkedEnvelopeActivity cap ρ 1 0 M p) < ⊤ ∧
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
        (∀ f m β col, Even f → 0 < f → marked m →
          Tendsto (fun L => mass (κ/2) L (V L f m β col - Y f m β col)) atTop (𝓝 0)) ∧
        (z = nativeStepRatio D g 0 →
          ∀ (orders : RouteBReferenceOrders) hfin, orders.PinnedViaUV D →
          ∀ c : Fin 3 → Fin 2 → ℂ, a = packet9ChiralityTransport D c →
          ∀ f m β col, Even f → 0 < f → marked m →
          Y f m β col = prepared D g 0 (packet9RouteBReferencePlaneSeed D g c orders hfin) f m β col) := by
  classical
  let n := Fintype.card SelectedPlaneLeg
  letI : Nonempty SelectedPlaneLeg := ⟨((false,false),JetMultiIndex.zero)⟩
  let d := 2*(n : ℝ)*ρ
  have hd : 0 < d := by
    have hn : 0 < (n : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card SelectedPlaneLeg)
    dsimp [d]
    positivity
  obtain ⟨κ,δ,hκ,hδ,H⟩ := selectedFiniteWindowMarkedUVJointSeedWithOrders_of_ratioPassages P d hd
  refine ⟨κ,δ,hκ,hδ,?_⟩
  intro i g hg D t Side F w mass Z z hz hZ hCut cap a marked
  let Tag := Σ m : {m : ℕ // marked m}, Fin m.val → Fin 3
  haveI : Finite {m : ℕ // marked m} :=
    Finite.of_injective (fun m => (⟨m.val,Nat.lt_succ_of_le m.property.2⟩ : Fin (cap + 1)))
      (fun _ _ h => Subtype.ext (congrArg Fin.val h))
  letI : Fintype Tag := Fintype.ofFinite _
  choose C hC k top u v Y hk hTop hRows hY using
    fun p : Tag => H i g hg Z z hz hZ hCut p.1.property.1 (fun l χ => a (p.2 l) (decide (χ = 1)))
  let total := ∑ p : Tag, C p
  have hTotal : total < ⊤ := ENNReal.sum_lt_top.mpr fun p _ => (hC p)
  let E (p : PlaneInputIndex) := if marked p.2.1 then (ENNReal.ofReal (d^p.1))⁻¹*total else 0
  have hBound (p : Tag) : C p ≤ total := Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ p)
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
      (ENNReal.ofReal (d^f.val))⁻¹*total := mul_le_mul' le_rfl (hBound p)
  have hEvent : ∀ᶠ L : Side in atTop, ∀ p : Tag, _ :=
    eventually_all.mpr hRows
  refine ⟨E,fun L N => bare (fun p => u p L N),fun L => bare (fun p => v p L),bare Y,?_,
    markedSeedGeometricActivity_lt_top cap ρ hρ total hTotal,?_,?_,?_,?_⟩
  · rintro ⟨f,m,β,col⟩
    by_cases hm : marked m
    · simpa only [E,ite_eq_left hm] using
        ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (pow_pos hd f)).ne').lt_top hTotal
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
    · simpa only [finiteWindowBareMarkedVertex,f',ite_eq_left hβ] using (hY q f' (Prod.fst ∘ β)).2.1
    · simpa only [finiteWindowBareMarkedVertex,f',ite_eq_right hβ,sub_self,mass,VectorMeasure.variation_zero,
        lintegral_zero_measure] using tendsto_const_nhds
  · intro hzNative orders hfin hPinned c ha f m β col hf hf₀ hm
    let q : Tag := ⟨⟨m,hm⟩,col⟩
    let f' : F := ⟨f,hf,hf₀⟩
    rw [show bare Y f m β col = finiteWindowBareMarkedVertex (Y q) ⟨f',β⟩ from hBare Y q f' β]
    have hf₂ : 2 ≤ f := by
      obtain ⟨l,hl⟩ := hf
      omega
    by_cases hβ : ∀ l, (β l).2 = JetMultiIndex.zero
    · rw [show finiteWindowBareMarkedVertex (Y q) ⟨f',β⟩ =
          Y q f' (Prod.fst ∘ β) by simp [finiteWindowBareMarkedVertex,hβ]]
      obtain ⟨_,_,R,S,hR,hS,hSum⟩ := hY q f' (Prod.fst ∘ β)
      have hSide : Tendsto (Subtype.val : Side → ℝ) atTop atTop :=
        (atTop_Ici_eq (max 1 t⁻¹)) ▸ tendsto_comap
      have hζ (x : ℂ) (hx : ‖x‖ < 1) : 1+x ≠ 0 := by
        apply ne_zero_of_norm_sub_one_lt_one
        simpa only [add_sub_cancel_left] using hx
      have hSmall : ∀ᶠ L : Side in atTop, ‖Z L.val‖ < 1 :=
        (hZ.norm.comp hSide).eventually (Iio_mem_nhds (hz.trans_lt (by norm_num)))
      have hRatio : ∀ᶠ L : Side in atTop, 1 + Z L.val ≠ 0 ∧
          Tendsto (fun N => zAt (w L N) g 0) atTop (𝓝 (Z L.val)) := by
        filter_upwards [hSmall, hSide.eventually hCut] with L hL hCutL
        exact ⟨hζ _ hL,hCutL (w L 0).pos⟩
      rw [ha] at hR
      exact routeB_preparedAllOrderSeed_eq_of_sideOrderLimits D g c orders hfin (top q) (k q)
        hf₂ hf hm.1 β col hβ Z (hzNative ▸ hζ _ (hz.trans_lt (by norm_num))) (hzNative ▸ hZ)
        R S (Y q f' (Prod.fst ∘ β)) hRatio hR hS hSum
        (fun χ r E _ => (hPinned.everyTop f m hf₂ χ (fun l => (β l).1) r).2 (top q) E)
    · have hβ' : ¬ ∀ l : Fin f'.val, (β l).2 = JetMultiIndex.zero := hβ
      simp only [finiteWindowBareMarkedVertex, ite_eq_right hβ']
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.1.ne'
      simp [prepared, packet9RouteBReferencePlaneSeed_apply D g c orders hfin hf₂ hf, hβ]

/-- The bounded-source seed envelope with its signed reads and weighted limits. -/
theorem packet9SelectedMarkedSeedEnvelope_of_ratioPassages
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
      let mass (ν : ℝ) (L : Side) {f m : ℕ} (u : VM f m) :=
        letI : Fact (0 < t*L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) (w L 0).pos⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (t*L.val) ν x ∂u.variation
      ∀ (Z : ℝ → ℂ) (z : ℂ), ‖z‖ ≤ 1/201 → Tendsto Z atTop (𝓝 z) →
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g 0) atTop (𝓝 (Z L))) →
      ∀ (cap : ℕ) (a : Fin 3 → Bool → ℂ),
        let marked (m : ℕ) := 0 < m ∧ m ≤ cap
        ∃ (M : PlaneInputIndex → ℝ≥0∞)
        (U : Side → ℕ → SelectedPlaneWords) (V : Side → SelectedPlaneWords) (Y : SelectedPlaneWords),
        (∀ p, M p < ⊤) ∧ (∑' p, packet9MarkedEnvelopeActivity cap ρ 1 0 M p) < ⊤ ∧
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
  obtain ⟨κ,d,hκ,hd,H⟩ := packet9SelectedMarkedSeedEnvelopeWithPinnedPlane_of_ratioPassages P ρ hρ
  refine ⟨κ,d,hκ,hd,?_⟩
  intro i g hg D t Side F w mass Z z hz hZ hCut cap a marked
  obtain ⟨M,U,V,Y,hM,hAct,hPlane,hRows,hLimit,_⟩ := H i g hg Z z hz hZ hCut cap a
  exact ⟨M,U,V,Y,hM,hAct,hPlane,hRows,hLimit⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
