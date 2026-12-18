-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCarry
public import TiltedIsing.Impl.RG.RouteBReferenceOrders
public import TiltedIsing.Impl.RG.RouteBReferenceCompact
import TiltedIsing.Impl.RG.RouteBReferenceCompactSeedLimit
import TiltedIsing.Impl.RG.RouteBReferenceCompactNeutral

/-! # Evaluation of the restored run's incoming marked carry -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem mass_eq_bare_add_orders
    {Z : Type*} [MeasurableSpace Z] (μ : ℕ → VectorMeasure Z ℂ)
    (hfin : (∑' n, (μ n).variation univ) ≠ ⊤)
    (row : ℕ → ℂ) (a : ℂ) (hBare : μ 0 univ = a)
    (hRow : ∀ n, μ (n+1) univ = row n) :
    Summable row ∧ referenceUV_sumCoefficients μ hfin univ = a + ∑' r, row r := by
  have hS : Summable (fun n => μ n univ) := by
    apply Summable.of_enorm
    exact ne_top_of_le_ne_top hfin
      (ENNReal.tsum_le_tsum fun n => (μ n).enorm_measure_le_variation univ)
  have hTail : Summable (fun n => μ (n+1) univ) := hS.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  refine ⟨hTail.congr hRow, ?_⟩
  calc
    referenceUV_sumCoefficients μ hfin univ = ∑' n, μ n univ := rfl
    _ = μ 0 univ + ∑' n, μ (n+1) univ := by
      simpa only [Finset.sum_range_one] using (hS.sum_add_tsum_nat_add 1).symm
    _ = _ := congrArg₂ (· + ·) hBare (tsum_congr hRow)

/-- On the selected density disc, the incoming zero-transfer carry of the
oriented run is the edge amplitude. The compact field-pinned seed
supplies the UV orders used in the scalar evaluation. -/
theorem routeBSelectedOrientedCarry_on_compactWidths
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (a d : ℝ) (ha : 0 < a) (hd : 0 < d) :
    ∃ R > 0, ∃ V : K → RouteBReferenceOrders,
      (∃ κ > 0, ∃ price > 0, ∃ γ > 0, ∃ C > 0, ∀ w : K,
        let E (f m r : ℕ) :=
          if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight κ)
            (fun χ β => V w f m hf χ β r) else 0
        (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f * price^m) *
          ∑' r : ℕ, ENNReal.ofReal (γ^r) * E f m r) ≤ ENNReal.ofReal C ∧
        ∀ u : ℂ, ‖u‖ ≤ γ →
          (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f * price^m) *
            ∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) * E f m (r+1)) ≤
              ENNReal.ofReal (C/γ * ‖u‖)) ∧
      ∀ i : W.weights × DressedSourceParameter s.val b,
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        ∀ hw : packet7InitialRadius D / 2 ∈ K,
          let V₀ := V ⟨_, hw⟩
          (∀ f m hf χ (β : Fin f → Bool × Bool) ω,
            (∑ l, if (β l).1 = ω then (if (β l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
            ∀ r, V₀ f m hf χ β r = 0) ∧
          (∀ f m (hf : 2 ≤ f) χ β,
            let o : Fin f ⊕ Fin m := .inl ⟨0, by omega⟩
            let width := packet7InitialRadius D / 2
            ∀ r, (∀ᵐ x ∂(V₀ f m hf χ β r).variation, x o = 0) ∧
              ∀ top E, ViaUV D 0 (fun L hL M =>
                let hT := mul_pos (packet7C3PositionScale_pos D) hL
                letI : Fact (0 < width * L) := ⟨hT⟩
                nativeUVC3TopCoefficient (width * L) width hT (packet7C3PositionScale_pos D)
                  top 0 M r χ β o E) (V₀ f m hf χ β r E)) ∧
          (d ≤ (packet7C3Parameters D).discriminant →
          ∀ (g : ℝ), ‖g‖ < R → ∀ L₀, vacuumRatio D g L₀ →
          ∀ (bWide : ℝ), 0 < bWide → 2*bWide < Real.pi → ∀ (c : Fin 3 → Fin 2 → ℂ),
          ∃ hfin : ∀ f m hf χ α, (∑' n, (((g : ℂ) /
            (packet7C3Parameters D).discriminant)^n • V₀ f m hf χ α n).variation univ) ≠ ⊤,
            ∀ (e : CoefficientRgEdge) (j : Fin 2),
              (routeBOrientedTaylorRun A bWide g c V₀ hfin).toPrimitive.sourceCarry 0 e j j =
                c e.2 j) := by
  classical
  obtain ⟨κ, hκ, price, hPrice, γ, hγ, C, hC, U₀, hV, hMass⟩ :=
    nativeUVC3_planeEndpoint_on_compact K hK hpos a ha ⟨1, by norm_num⟩
  let V (w : K) : RouteBReferenceOrders := fun f m hf χ β r => U₀ f m hf χ β w r
  obtain ⟨δ, hδ, hCarry⟩ := routeBSelectedOrientedCarry_eq_of_P250_signedMass P
  refine ⟨min (γ*d) δ, lt_min (mul_pos hγ hd) hδ, V,
    ⟨κ, hκ, price, hPrice, γ, hγ, C, hC, hMass⟩, ?_⟩
  intro i A D hw V₀
  refine ⟨?_, ?_, ?_⟩
  · refine routeBReferenceOrders_neutral_of_compactLimits hpos V ?_ ⟨_, hw⟩
    intro f m hf χ β
    obtain ⟨U, C, η, hC, hη, hCut, hVol, _⟩ := hV f m hf χ β
    exact ⟨U, C, η, hC, hη, hCut, hVol⟩
  · intro f m hf χ β o width r
    obtain ⟨U, C, η, hC, hη, hCut, hVol, hPin⟩ := hV f m hf χ β
    refine ⟨hPin ⟨_, hw⟩ r, ?_⟩
    intro top E
    exact routeB_nativeUVOrder_viaUV_of_compactLimits D χ β o
      (U ⟨_, hw⟩) (V₀ f m hf χ β) C η hC hη (hCut ⟨_, hw⟩)
      (fun n ε hε => (hVol n ε hε).mono fun _ h => h ⟨_, hw⟩) top r E
  · intro hDet g hg L₀ hVac wide hwide hπ c
    have hscaled : ‖(g : ℂ) / (packet7C3Parameters D).discriminant‖ ≤ γ := by
      have hposDet := hd.trans_le hDet
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hposDet.le]
      exact (div_le_iff₀ hposDet).mpr ((hg.le.trans (min_le_left _ _)).trans
        (mul_le_mul_of_nonneg_left hDet hγ.le))
    have hfin := routeBReferenceOrders_finite_of_jointMass V₀ ha hPrice hκ.le
      (hMass ⟨_, hw⟩).1 _ hscaled
    refine ⟨hfin, ?_⟩
    let χw (w : ℤˣ) : Fin 1 → Bool := fun _ => decide (w = 1)
    have hOrders (w : ℤˣ) (β : Fin 2 → Bool × Bool) :=
      hV 2 1 (by decide) (χw w) β
    have hMass (w : ℤˣ) (β : Fin 2 → Bool × Bool) :
        let χ := χw w
        let a₀ : ℂ := if β = ![(χ 0, true), (χ 0, false)] then 1/2
          else if β = ![(χ 0, false), (χ 0, true)] then -(1/2) else 0
        let row (r : ℕ) := ((g : ℂ) / (packet7C3Parameters D).discriminant)^(r+1) *
          markedUVOrders D w 2 (by decide) β (r+1) univ
        Summable row ∧ routeBReferenceUVMeasure D g V₀ 2 1 (by decide) χ β
          (hfin 2 1 (by decide) χ β) univ = a₀ + ∑' r, row r := by
      obtain ⟨U, B, ε, hB, hε, hCut, hVol, _⟩ := hOrders w β
      let side (k : ℕ) : Ici (1 : ℝ) :=
        ⟨referencePlanar_side k, by
          unfold referencePlanar_side
          exact le_add_of_nonneg_left (Nat.cast_nonneg _)⟩
      have hSide : Tendsto side atTop atTop := by
        apply tendsto_atTop.mpr
        intro t
        exact referencePlanar_side_tendsto.eventually_ge_atTop t.val
      have hVar (r : ℕ) : Tendsto (fun k =>
          VectorMeasure.etvDist (U ⟨_, hw⟩ (side k) r) (V₀ 2 1 (by decide) (χw w) β r))
          atTop (𝓝 0) := by
        exact ENNReal.tendsto_nhds_zero.mpr fun η hη =>
          (hSide.eventually (hVol r η hη)).mono fun k hk => hk ⟨_, hw⟩
      obtain ⟨hBare, hPos⟩ := routeB_fieldPinnedOrders_mass_of_compactLimits D V₀ w β
        (fun k => U ⟨_, hw⟩ (side k)) B ε hB hε
        (fun k => hCut ⟨_, hw⟩ (side k) ⟨1, by norm_num⟩ k) hVar
      dsimp only
      unfold routeBReferenceUVMeasure
      apply mass_eq_bare_add_orders
      · simpa only [pow_zero, one_smul] using hBare
      · intro n
        rw [smul_apply, smul_eq_mul, hPos n]
    intro e j
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D j)
    let χ := χw w
    let K₀ : Fin 2 → Bool × Bool := fun l => (χ 0, if l = 0 then true else false)
    let J₀ : Fin 2 → Bool × Bool := fun l => (χ 0, if l = 0 then false else true)
    have hK₀ : K₀ = ![(χ 0, true), (χ 0, false)] := by funext l; fin_cases l <;> rfl
    have hJ₀ : J₀ = ![(χ 0, false), (χ 0, true)] := by funext l; fin_cases l <;> rfl
    have hNe : K₀ ≠ J₀ := fun h => by have hh := congrFun h 0; simp [K₀, J₀] at hh
    refine hCarry i g ?_ L₀ hVac wide hwide hπ c V₀ hfin e j ?_ ?_ ?_
    · rw [Complex.norm_real]
      exact hg.trans_le (min_le_right _ _)
    · intro u β n
      obtain ⟨_, _, _, _, _, _, _, hPin⟩ := hV 2 1 (by decide) u β
      exact hPin ⟨_, hw⟩ n
    · intro u hu
      let w' : ℤˣ := if u 0 then 1 else -1
      have hχ : χw w' = u := by
        funext l
        fin_cases l
        cases h : u 0 <;> simp [χw, w', h]
      have hOther : χ 0 ≠ decide (w' = 1) :=
        fun h => hu (by rw [← hχ]; funext l; exact h.symm)
      have hOpp (t : Bool) :
          let β : Fin 2 → Bool × Bool := fun l => (χ 0, if l = 0 then t else !t)
          routeBReferenceUVMeasure D g V₀ 2 1 (by decide) u β
            (hfin 2 1 (by decide) u β) univ = 0 := by
        intro β
        have h₁ : β ≠ ![(u 0, true), (u 0, false)] := fun h =>
          hOther ((congrArg Prod.fst (congrFun h 0)).trans (congrFun hχ 0).symm)
        have h₂ : β ≠ ![(u 0, false), (u 0, true)] := fun h =>
          hOther ((congrArg Prod.fst (congrFun h 0)).trans (congrFun hχ 0).symm)
        have hPos (r : ℕ) : markedUVOrders D w' 2 (by decide) β (r+1) univ = 0 :=
          routeB_markedUVOrders_opposite_pair_mass_eq_zero D w' (χ 0) t (r+1) hOther
        obtain ⟨_, h⟩ := hMass w' β
        dsimp only at h
        rw [hχ] at h
        simpa only [ite_eq_right h₁, ite_eq_right h₂, hPos, mul_zero, tsum_zero, add_zero] using h
      exact ⟨hOpp true, hOpp false⟩
    · obtain ⟨hSumK, hMk⟩ := hMass w K₀
      obtain ⟨hSumJ, hMj⟩ := hMass w J₀
      dsimp only at hMk hMj ⊢
      have hJK : J₀ ≠ ![(χ 0, true), (χ 0, false)] := fun h => hNe (hK₀.trans h.symm)
      rw [hMk, hMj, ite_eq_left hK₀, ite_eq_right hJK, ite_eq_left hJ₀]
      calc
        _ = 1 + ((∑' r, ((g : ℂ) / (packet7C3Parameters D).discriminant)^(r+1) *
            markedUVOrders D w 2 (by decide) K₀ (r+1) univ) -
            (∑' r, ((g : ℂ) / (packet7C3Parameters D).discriminant)^(r+1) *
            markedUVOrders D w 2 (by decide) J₀ (r+1) univ)) := by ring
        _ = _ := by
          rw [← hSumK.tsum_sub hSumJ]
          simp_rw [← mul_sub]
          rfl

end TiltedIsing.Impl.RG.Packet3
