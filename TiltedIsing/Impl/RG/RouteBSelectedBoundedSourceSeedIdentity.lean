-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePlaneSeed
public import TiltedIsing.Impl.RG.RouteBSelectedMarkedSeedAlignment
import all TiltedIsing.Impl.RG.RouteBReferenceSharedSeed
import all TiltedIsing.Impl.RG.RouteBReferenceEndpoint
import all TiltedIsing.Impl.RG.SelectedTwoSourceRestoredSeedOrder
import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits
import TiltedIsing.Impl.RG.FiniteWindowEventualViaUV

/-! # The divided UV seed at every positive source degree -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 Packet3

/-- Summing the pinned UV orders at the physical top gives the all-order
receiver seed with its ordered density factors. -/
theorem routeB_planeSeed_hasSum_and_viaUV_of_pinnedOrders
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤)
    (top : NativeUVC3TopDilation) {f m : ℕ} (hf : 2 ≤ f) (he : Even f)
    (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3)
    (hβ : ∀ l, (β l).2 = JetMultiIndex.zero) (E : Set (Pos f m)) :
    let s := packet7InitialRadius D / 2
    let o : Slots f m := .inl ⟨0, by omega⟩
    (∀ χ r, ViaUV D 0 (fun L hL N =>
      let hT := mul_pos (packet7C3PositionScale_pos D) hL
      letI : Fact (0 < s * L) := ⟨hT⟩
      nativeUVC3TopCoefficient (s*L) s hT (packet7C3PositionScale_pos D)
        top 0 N r χ (fun l => (β l).1) o E) (V f m hf χ (fun l => (β l).1) r E)) →
    ∃ A : ℕ → ℂ, HasSum A (packet9RouteBReferencePlaneSeed D g c V hfin f m β col E) ∧
      ∀ r, ViaUV D 0
        (seedOrder D g (packet9ChiralityTransport D c) top β col o r E) (A r) := by
  classical
  intro s o hUV
  let P := packet7C3Parameters D
  let cB := packet9ChiralityTransport D c
  let weight (χ : Fin m → Bool) := ∏ l, cB (col l) (χ l) /
    ((s : ℂ) * P.sqrtDisc * packet9InitialDensity D g (if χ l then 1 else -1))
  let u (χ : Fin m → Bool) (r : ℕ) := ((g : ℂ) / P.discriminant)^r • V f m hf χ (fun l => (β l).1) r
  let A (r : ℕ) := ∑ χ, ((m.factorial : ℂ) * weight χ) * u χ r E
  have hSeries (χ : Fin m → Bool) :
      HasSum (fun r => u χ r E) (routeBReferenceUVMeasure D g V f m hf χ
        (fun l => (β l).1) (hfin _ _ _ _ _) E) := by
    have hE' : (∑' r, ‖u χ r E‖ₑ) ≠ ⊤ :=
      ne_top_of_le_ne_top (hfin f m hf χ (fun l => (β l).1)) (ENNReal.tsum_le_tsum fun r =>
        (VectorMeasure.enorm_measure_le_variation (u χ r) E).trans (measure_mono (subset_univ E)))
    have hs : Summable (fun r => u χ r E) :=
      Summable.of_norm (by simpa using ENNReal.summable_toReal hE')
    exact hs.hasSum
  refine ⟨A, ?_, ?_⟩
  · rw [packet9RouteBReferencePlaneSeed_apply D g c V hfin hf he, if_pos hβ]
    simpa only [A, weight, cB, s, P, packet7C3SeedScale_eq, Complex.ofReal_mul,
      FunLike.coe_sum, smul_apply, smul_eq_mul, Finset.sum_apply] using
      hasSum_sum (s := Finset.univ) (fun χ _ => (hSeries χ).mul_left ((m.factorial : ℂ) * weight χ))
  · intro r
    let fac := (m.factorial : ℂ) * ((g : ℂ) / P.discriminant)^r
    let term (χ : Fin m → Bool) (L : ℝ) (hL : 0 < L) (N : ℕ) :=
      let hT := mul_pos (packet7C3PositionScale_pos D) hL
      letI : Fact (0 < s * L) := ⟨hT⟩
      nativeUVC3TopCoefficient (s*L) s hT (packet7C3PositionScale_pos D)
        top 0 N r χ (fun l => (β l).1) o E
    have h := routeB_viaUV_weightedFinsetSum D Finset.univ term
      (fun χ => V f m hf χ (fun l => (β l).1) r E) (fun χ => fac * weight χ) (fun χ _ => hUV χ r)
    have hFn : (fun L hL N => ∑ χ, (fac * weight χ) * term χ L hL N) =
        seedOrder D g cB top β col o r E := by
      funext L hL N
      rw [seedOrder, ite_eq_left hβ]
      simp only [← Finset.mul_sum, mul_assoc, term, fac, weight, s, P]
    rw [hFn] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro χ _
    simp only [A, fac, u, VectorMeasure.smul_apply, smul_eq_mul]
    ring

/-- The actual divided UV seed from the physical order limits agrees
with the prepared receiver seed at every positive source degree. -/
theorem routeB_preparedAllOrderSeed_eq_of_pinnedUVRows
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤)
    (top : NativeUVC3TopDilation) (k : ℤ)
    {f m : ℕ} (hf : 2 ≤ f) (he : Even f) (hm : 0 < m)
    (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3)
    (hβ : ∀ l, (β l).2 = JetMultiIndex.zero)
    (Z : ℝ → ℂ) (hz : 1 + nativeStepRatio D g 0 ≠ 0)
    (hZ : Tendsto Z atTop (𝓝 (nativeStepRatio D g 0)))
    (R : ℕ → (Fin m → ℤˣ) → ℝ → VM f m) (S : ℕ → (Fin m → ℤˣ) → VM f m)
    (Y : VM f m) :
    let s := packet7InitialRadius D / 2
    let cB := packet9ChiralityTransport D c
    let o : Slots f m := .inl ⟨0, by omega⟩
    (∀ χ r E, MeasurableSet E → ViaUV D 0 (fun L hL N =>
      let hT := mul_pos (packet7C3PositionScale_pos D) hL
      letI : Fact (0 < s * L) := ⟨hT⟩
      nativeUVC3TopCoefficient (s*L) s hT (packet7C3PositionScale_pos D)
        top 0 N r χ (fun l => (β l).1) o E) (V f m hf χ (fun l => (β l).1) r E)) →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, 1 + Z L ≠ 0 ∧
      Tendsto (fun N : ℕ => zAt ⟨D,L,hL,N⟩ g 0) atTop (𝓝 (Z L)) ∧
      ∀ r ω, Tendsto (fun N : ℕ => VectorMeasure.etvDist
        (finiteWindowMarkedUVRow ⟨D,L,hL,N⟩ g top ((N : ℤ)-k-1).toNat (by omega)
          (fun i χ => cB (col i) (decide (χ = 1))) (Prod.fst ∘ β) r ω) (R r ω L)) atTop (𝓝 0)) →
    (∀ r ω, Tendsto (fun L => VectorMeasure.etvDist (R r ω L) (S r ω)) atTop (𝓝 0)) →
    (∀ E, MeasurableSet E → HasSum (fun x : ℕ × (Fin m → ℤˣ) => S x.1 x.2 E) (Y E)) →
    Y = prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin) f m β col := by
  classical
  intro s cB o hUV hCut hPeriod hSum
  have hf₀ : 0 < f := by omega
  let v := packet9RouteBReferencePlaneSeed D g c V hfin
  let z := nativeStepRatio D g 0
  let div (z : ℂ) := (1+z)⁻¹ ^ (f/2)
  suffices hY : Y = div z • v f m β col by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simpa [prepared,div,z,v] using hY
  ext E hE : 1
  obtain ⟨A,hA,hVia⟩ := routeB_planeSeed_hasSum_and_viaUV_of_pinnedOrders
    D g c V hfin top hf he β col hβ E (fun χ r => hUV χ r E hE)
  have hDiv {ι : Type} {p : Filter ι} {u : ι → ℂ} {t : ℂ}
      (ht : 1+t ≠ 0) (h : Tendsto u p (𝓝 t)) :
      Tendsto (fun i => div (u i)) p (𝓝 (div t)) :=
    ((tendsto_const_nhds.add h).inv₀ ht).pow _
  let M₀ : ℤ := max 0 (k+1)
  let e := (M₀-k-1).toNat
  have hM₀ : 0 ≤ M₀ := le_max_left ..
  have he₀ : 0 ≤ M₀-k-1 := by dsimp only [M₀]; omega
  have hIdx (N : ℕ) : (((N + M₀.toNat : ℕ) : ℤ)-k-1).toNat = N + e := by
    dsimp only [e]
    omega
  have hOrder (r : ℕ) : (∑ ω : Fin m → ℤˣ, S r ω E) = div z * A r := by
    let F (L : ℝ) := if hL : 0 < L then seedOrder D g cB top β col o r E L hL else 0
    obtain ⟨hFixed,hLimit⟩ := viaUVEventually_of_viaUV (hVia r)
    change ∀ᶠ L in atTop, Tendsto (F L) atTop (𝓝 (limUnder atTop (F L))) at hFixed
    change Tendsto (fun L => limUnder atTop (F L)) atTop (𝓝 (A r)) at hLimit
    have hSumLimit := tendsto_finsetSum Finset.univ (fun ω _ =>
      tendsto_apply_of_variation (hPeriod r ω) E)
    have hCombined := (hDiv hz hZ).mul hLimit
    refine tendsto_nhds_unique hSumLimit (hCombined.congr' ?_)
    filter_upwards [hCut,hFixed,eventually_gt_atTop (0 : ℝ)] with L hL hF hPos
    obtain ⟨hZL,hZCut,hRows⟩ := hL hPos
    let w (N : ℕ) : Window := ⟨D,L,hPos,N⟩
    let frow (N : ℕ) :=
      ∑ ω : Fin m → ℤˣ, finiteWindowMarkedUVRow (w N) g top ((N : ℤ)-k-1).toNat hf₀
        (fun i χ => cB (col i) (decide (χ = 1))) (Prod.fst ∘ β) r ω E
    have hR : Tendsto frow atTop (𝓝 (∑ ω, R r ω L E)) :=
      tendsto_finsetSum Finset.univ (fun ω _ => tendsto_apply_of_variation (hRows r ω) E)
    have hProd := ((hDiv hZL hZCut).comp (tendsto_add_atTop_nat M₀.toNat)).mul
      (hF.comp (tendsto_add_atTop_nat e))
    refine tendsto_nhds_unique hProd ((hR.comp (tendsto_add_atTop_nat M₀.toNat)).congr fun N => ?_)
    change frow (N+M₀.toNat) = div (zAt (w (N+M₀.toNat)) g 0) * F L (N+e)
    simp only [frow, hIdx, F, dite_eq_left hPos]
    exact routeB_markedUVRow_sum_eq_divided_seedOrder _ _ _ _ hf₀ β col hβ (N+e) r E
  have hGrouped : HasSum (fun r : ℕ => ∑ ω : Fin m → ℤˣ, S r ω E) (Y E) :=
    (hSum E hE).prod_fiberwise fun r => hasSum_fintype (fun ω => S r ω E)
  have hEq := hGrouped.unique ((hA.mul_left (div z)).congr_fun hOrder)
  simpa only [VectorMeasure.smul_apply, smul_eq_mul, v] using hEq

/-- The order limits of the priced marked seed, taken on its side-length
tail, identify the positive-source word of the prepared receiver seed. -/
theorem routeB_preparedAllOrderSeed_eq_of_sideOrderLimits
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤)
    (top : NativeUVC3TopDilation) (k : ℤ)
    {f m : ℕ} (hf : 2 ≤ f) (he : Even f) (hm : 0 < m)
    (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3)
    (hβ : ∀ l, (β l).2 = JetMultiIndex.zero)
    (Z : ℝ → ℂ) (hz : 1 + nativeStepRatio D g 0 ≠ 0)
    (hZ : Tendsto Z atTop (𝓝 (nativeStepRatio D g 0))) :
    let t := packet7InitialRadius D / 2
    let o : Slots f m := .inl ⟨0, by omega⟩
    let cB := packet9ChiralityTransport D c
    let Side := Ici (max 1 (packet7InitialRadius D / 2)⁻¹)
    let w (L : Side) (N : ℕ) : Window :=
      ⟨D,L.val,zero_lt_one.trans_le ((le_max_left _ _).trans L.property),N⟩
    ∀ (R : (ℕ × (Fin m → ℤˣ)) → Side → VM f m)
      (S : (ℕ × (Fin m → ℤˣ)) → VM f m) (Y : VM f m),
      (∀ᶠ L : Side in atTop, 1 + Z L.val ≠ 0 ∧
        Tendsto (fun N => zAt (w L N) g 0) atTop (𝓝 (Z L.val))) →
      (∀ᶠ L : Side in atTop, ∀ i, Tendsto (fun N => VectorMeasure.etvDist
        (finiteWindowMarkedUVRow (w L N) g top ((N : ℤ)-k-1).toNat (by omega)
          (fun j χ => cB (col j) (decide (χ = 1))) (Prod.fst ∘ β) i.1 i.2) (R i L))
        atTop (𝓝 0)) →
      (∀ i, Tendsto (fun L => VectorMeasure.etvDist (R i L) (S i)) atTop (𝓝 0)) →
      (∀ E, MeasurableSet E → HasSum (fun i => S i E) (Y E)) →
      (∀ χ r E, MeasurableSet E → ViaUV D 0 (fun L hL N =>
        let hT := mul_pos (packet7C3PositionScale_pos D) hL
        letI : Fact (0 < t * L) := ⟨hT⟩
        nativeUVC3TopCoefficient (t*L) t hT (packet7C3PositionScale_pos D)
          top 0 N r χ (fun l => (β l).1) o E) (V f m hf χ (fun l => (β l).1) r E)) →
      Y = prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin) f m β col := by
  intro t o cB Side w R S Y hRatio hCut hPeriod hSum hUV
  have hf₀ : 0 < f := by omega
  let base := max 1 (packet7InitialRadius D / 2)⁻¹
  let J (L : ℝ) : Side := ⟨max base L, le_max_left ..⟩
  have hJ : Tendsto J atTop atTop := tendsto_atTop.2 fun A =>
    (eventually_ge_atTop A.val).mono fun _ h => h.trans (le_max_right ..)
  have hcut : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, 1 + Z L ≠ 0 ∧
      Tendsto (fun N : ℕ => zAt ⟨D,L,hL,N⟩ g 0) atTop (𝓝 (Z L)) ∧
      ∀ r ω, Tendsto (fun N : ℕ => VectorMeasure.etvDist
        (finiteWindowMarkedUVRow ⟨D,L,hL,N⟩ g top ((N : ℤ)-k-1).toNat hf₀
          (fun i χ => cB (col i) (decide (χ = 1))) (Prod.fst ∘ β) r ω) (R (r,ω) (J L)))
        atTop (𝓝 0) := by
    filter_upwards [hJ.eventually hRatio, hJ.eventually hCut, eventually_ge_atTop base]
      with L hR hC hSide hL
    have hval : (J L).val = L := max_eq_right hSide
    have hw (N : ℕ) : w (J L) N = ⟨D,L,hL,N⟩ := by
      dsimp only [w]
      congr
    exact ⟨by simpa only [hval] using hR.1, by simpa only [hw,hval] using hR.2,
      fun r ω => by simpa only [hw] using hC (r,ω)⟩
  exact routeB_preparedAllOrderSeed_eq_of_pinnedUVRows D g c V hfin top k hf he hm
    β col hβ Z hz hZ (fun r ω L => R (r,ω) (J L)) (fun r ω => S (r,ω)) Y hUV hcut
    (fun r ω => (hPeriod (r,ω)).comp hJ) hSum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
