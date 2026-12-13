import Target


private theorem ramseyResidue_add_period {p : ℝ} (hp : p ≠ 0) (x : ℝ) (z : ℤ) :
    ramseyResidue p (x + z*p) = ramseyResidue p x := by
  have hdiv : (x + (z : ℝ)*p)/p = x/p + z := by
    field_simp [hp]
  unfold ramseyResidue
  rw [hdiv, Int.floor_add_intCast]
  push_cast
  ring

private theorem ramseyIndex_even (k : ℕ) :
    ∃ z : ℤ, (k : ℝ)^2 - (k : ℝ) = 2 * (z : ℝ) := by
  obtain ⟨w, hw⟩ := Nat.even_mul_pred_self k
  refine ⟨w, ?_⟩
  cases k with
  | zero =>
    have hw0 : w = 0 := by simp at hw; omega
    simp [hw0]
  | succ k =>
    rw [Nat.succ_sub_one] at hw
    have hwR : ((k+1 : ℕ) : ℝ) * (k : ℝ) = (w : ℝ) + w := by exact_mod_cast hw
    push_cast at hwR ⊢
    nlinarith

private theorem ramseyCircleGap_shift {p : ℝ} (hp : p ≠ 0) (M : ℕ) (u β : ℝ) :
    ramseyCircleGap p M (u+p/2) (β-p/2) = ramseyCircleGap p M u β := by
  classical
  have he (k : ℕ) :
      ramseyResidue p (-(u+p/2)*(k : ℝ)^2-(β-p/2)*k)
        = ramseyResidue p (-u*(k : ℝ)^2-β*k) := by
    obtain ⟨z, hz⟩ := ramseyIndex_even k
    have harg : -(u+p/2)*(k : ℝ)^2-(β-p/2)*k =
        -u*(k : ℝ)^2-β*k+(-z : ℤ)*p := by
      push_cast
      linear_combination -(p/2)*hz
    rw [harg, ramseyResidue_add_period hp]
  have himage : ((Finset.range M).image fun k =>
      ramseyResidue p (-(u+p/2)*(k : ℝ)^2-(β-p/2)*k)) =
      ((Finset.range M).image fun k => ramseyResidue p (-u*(k : ℝ)^2-β*k)) := by
    simp only [Finset.bind_def, Finset.pure_def, Finset.sup_singleton_apply,
      Finset.image_image, Function.comp_def]
    exact congrArg (fun f : ℕ → ℝ => (Finset.range M).image f) (funext he)
  unfold ramseyCircleGap
  rw [himage]

theorem ramseyMaxGap_half_period {p : ℝ} (hp : p ≠ 0) (M : ℕ) (u : ℝ) :
    ramseyMaxGap p M (u+p/2) = ramseyMaxGap p M u := by
  unfold ramseyMaxGap
  congr 1
  ext g
  constructor
  · rintro ⟨β,rfl⟩
    refine ⟨β+p/2, ?_⟩
    have eqn := ramseyCircleGap_shift hp M u (β+p/2)
    rw [add_sub_cancel_right] at eqn
    exact eqn.symm
  · rintro ⟨β,rfl⟩
    exact ⟨β-p/2, ramseyCircleGap_shift hp M u β⟩

theorem ramseyCenteredIndex_bound {N k : ℕ} (hk : k ≤ N) :
    k*(N-k) ≤ N^2/4 := by
  have hsum : k+(N-k)=N := Nat.add_sub_of_le hk
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  have hsumR : (k : ℝ) + ((N-k : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hsum
  have h : (k : ℝ) * ((N-k : ℕ) : ℝ) * 4 ≤ (N : ℝ)^2 := by
    rw [← hsumR]
    nlinarith [sq_nonneg ((k : ℝ)-((N-k : ℕ) : ℝ))]
  exact_mod_cast h


private def ramseyAdjacentGaps (xs : List ℝ) : List ℝ :=
  (xs.zip xs.tail).map fun pq => pq.2 - pq.1

private theorem ramseyMaxFold_le_iff (xs : List ℝ) (a b : ℝ) :
    xs.foldl max a ≤ b ↔ a ≤ b ∧ ∀ z ∈ xs, z ≤ b := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.forall_mem_cons]
    tauto

private theorem ramseyAdjacentGaps_cons (a b : ℝ) (xs : List ℝ) :
    ramseyAdjacentGaps (a :: b :: xs) = (b - a) :: ramseyAdjacentGaps (b :: xs) := rfl

private theorem ramseyList_cover (a : ℝ) (xs : List ℝ) (G : ℝ)
    (hG : ∀ z ∈ ramseyAdjacentGaps (a :: xs), z ≤ G)
    (x : ℝ) (hax : a ≤ x) (hxl : x < (a :: xs).getLastD 0) :
    ∃ y ∈ a :: xs, x < y ∧ y ≤ x + G := by
  induction xs generalizing a with
  | nil => simp at hxl; linarith
  | cons b xs ih =>
    rw [ramseyAdjacentGaps_cons, List.forall_mem_cons] at hG
    by_cases hxb : x < b
    · exact ⟨b, by simp, hxb, by linarith [hG.1]⟩
    · have hxl' : x < (b :: xs).getLastD 0 := by simpa using hxl
      obtain ⟨y, hy, hxy, hyG⟩ := ih b hG.2 (le_of_not_gt hxb) hxl'
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy, hyG⟩

private theorem ramseyResidue_bounds {p : ℝ} (hp : 0 < p) (x : ℝ) :
    0 ≤ ramseyResidue p x ∧ ramseyResidue p x < p := by
  unfold ramseyResidue
  exact ⟨Int.sub_floor_div_mul_nonneg x hp, Int.sub_floor_div_mul_lt x hp⟩

private def ramseyListGap (p : ℝ) (xs : List ℝ) : ℝ :=
  (ramseyAdjacentGaps xs ++ [p + xs.headD 0 - xs.getLastD 0]).foldl max 0

private theorem ramseyListGap_le_iff (p : ℝ) (xs : List ℝ) (G : ℝ) :
    ramseyListGap p xs ≤ G ↔
      0 ≤ G ∧ (∀ z ∈ ramseyAdjacentGaps xs, z ≤ G) ∧
        p + xs.headD 0 - xs.getLastD 0 ≤ G := by
  simp [ramseyListGap, ramseyMaxFold_le_iff, and_assoc]

private theorem ramseyPeriodic_cover {p : ℝ} (hp : 0 < p) (a : ℝ) (xs : List ℝ)
    (x : ℝ) :
    ∃ y ∈ a :: xs, ∃ n : ℤ, x < y + n*p ∧ y + n*p ≤ x + ramseyListGap p (a :: xs) := by
  let G := ramseyListGap p (a :: xs)
  have hG := (ramseyListGap_le_iff p (a :: xs) G).mp le_rfl
  let n : ℤ := ⌊(x-a)/p⌋
  let r : ℝ := x - n*p
  have hr : a ≤ r ∧ r < a+p := by
    have e : ramseyResidue p (x-a) = r-a := by unfold ramseyResidue r n; ring
    have h := ramseyResidue_bounds hp (x-a)
    rw [e] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  by_cases hrl : r < (a :: xs).getLastD 0
  · obtain ⟨y, hy, hry, hyG⟩ := ramseyList_cover a xs G hG.2.1 r hr.1 hrl
    exact ⟨y, hy, n, by dsimp [r] at hry; linarith, by dsimp [r] at hyG; linarith⟩
  · have hwrap := hG.2.2
    simp only [List.headD_cons] at hwrap
    refine ⟨a, by simp, n+1, ?_, ?_⟩ <;> push_cast
    · dsimp [r] at hr
      linarith [hr.2]
    · have hh := le_of_not_gt hrl
      dsimp [r] at hh
      linarith

private theorem ramseySortedAdjacent_empty {xs : List ℝ} (hs : xs.Pairwise (· ≤ ·))
    {a b : ℝ} (hab : (a,b) ∈ xs.zip xs.tail) :
    a ∈ xs ∧ b ∈ xs ∧ ∀ y ∈ xs, ¬ (a < y ∧ y < b) := by
  obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp hab
  have hi' : i + 1 < xs.length := by
    simp only [List.length_zip, Nat.lt_min, List.length_tail] at hi
    omega
  have hzip : (xs[i], xs[i+1]) = (a,b) := by
    simpa only [List.getElem_zip, List.getElem_tail] using h
  obtain ⟨ha, hb⟩ := Prod.mk.inj hzip
  subst a
  subst b
  refine ⟨List.getElem_mem _, List.getElem_mem _, ?_⟩
  intro y hy hy'
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  have hmon : ∀ (s t : ℕ) (hs' : s < xs.length) (ht' : t < xs.length), s ≤ t →
      xs[s] ≤ xs[t] := by
    intro s t hsp htp hst
    rcases eq_or_lt_of_le hst with rfl | hst
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hs s t hsp htp hst
  by_cases hj' : j ≤ i
  · exact (not_lt_of_ge (hmon j i hj (by omega) hj')) hy'.1
  · exact (not_lt_of_ge (hmon (i+1) j hi' hj (by omega))) hy'.2

private theorem ramseyListGap_le_of_cover {p G : ℝ} (hp : 0 < p) (hG : 0 ≤ G)
    (a : ℝ) (xs : List ℝ) (hs : (a :: xs).Pairwise (· ≤ ·))
    (hbounds : ∀ y ∈ a :: xs, 0 ≤ y ∧ y < p)
    (hcover : ∀ x : ℝ, ∃ y ∈ a :: xs, ∃ n : ℤ, x < y+n*p ∧ y+n*p ≤ x+G) :
    ramseyListGap p (a :: xs) ≤ G := by
  apply (ramseyListGap_le_iff _ _ _).mpr
  refine ⟨hG, ?_, ?_⟩
  · intro g hg
    obtain ⟨⟨l,r⟩, hlr, rfl⟩ := List.mem_map.mp hg
    obtain ⟨hl, hr, hempty⟩ := ramseySortedAdjacent_empty hs hlr
    obtain ⟨y, hy, n, hly, hyG⟩ := hcover l
    suffices r ≤ y + n*p by dsimp; linarith
    by_contra! hyr
    have hn : n = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hn | hn
      · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        have hh := mul_le_mul_of_nonneg_right hn' hp.le
        linarith [(hbounds y hy).2, (hbounds l hl).1]
      · have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have hh := mul_le_mul_of_nonneg_right hn' hp.le
        linarith [(hbounds y hy).1, (hbounds r hr).2]
    subst n
    simp at hly hyr
    exact hempty y hy ⟨hly, hyr⟩
  · let last := (a :: xs).getLastD 0
    obtain ⟨y, hy, n, hly, hyG⟩ := hcover last
    have hyLast : y ≤ last := by
      dsimp only [last]
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]
      exact hs.rel_getLast hy
    have hn : 1 ≤ n := by
      by_contra! hn
      have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast (show n ≤ 0 by omega)
      have hh := mul_nonpos_of_nonpos_of_nonneg hn' hp.le
      linarith
    have hay : a ≤ y := by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · exact (List.pairwise_cons.mp hs).1 y hy
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hh := mul_le_mul_of_nonneg_right hn' hp.le
    change p + a - last ≤ G
    linarith

private noncomputable def ramseyPoints (p : ℝ) (M : ℕ) (f : ℕ → ℝ) : Finset ℝ :=
  (Finset.range M).image fun k => ramseyResidue p (f k)

private theorem ramseyPoints_coverage {p : ℝ} (hp : 0 < p) {M : ℕ} (hM : 0 < M)
    (f : ℕ → ℝ) (x : ℝ) :
    ∃ k < M, ∃ n : ℤ, x < f k+n*p ∧ f k+n*p ≤
      x + ramseyListGap p ((ramseyPoints p M f).sort (· ≤ ·)) := by
  let xs := (ramseyPoints p M f).sort (· ≤ ·)
  have hmem : ramseyResidue p (f 0) ∈ xs := by
    simp only [xs, Finset.mem_sort, ramseyPoints, Finset.mem_image, Finset.mem_range]
    exact ⟨0, hM, rfl⟩
  cases hxs : xs with
  | nil => simp [hxs] at hmem
  | cons a tail =>
      obtain ⟨y, hy, n, hxy, hyG⟩ := ramseyPeriodic_cover hp a tail x
      have hy' : y ∈ xs := by simpa only [hxs] using hy
      simp only [xs, Finset.mem_sort, ramseyPoints, Finset.mem_image, Finset.mem_range] at hy'
      obtain ⟨k, hk, rfl⟩ := hy'
      refine ⟨k, hk, n-⌊f k / p⌋, ?_, ?_⟩
      · unfold ramseyResidue at hxy
        push_cast
        linarith
      · unfold ramseyResidue at hyG
        change f k + (↑(n - ⌊f k / p⌋) : ℝ) * p ≤ x + ramseyListGap p xs
        rw [hxs]
        push_cast
        linarith

private theorem ramseyPoints_bound_of_coverage {p G : ℝ} (hp : 0 < p) (hG : 0 ≤ G)
    {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ)
    (hcover : ∀ x : ℝ, ∃ k < M, ∃ n : ℤ, x < f k+n*p ∧ f k+n*p ≤ x+G) :
    ramseyListGap p ((ramseyPoints p M f).sort (· ≤ ·)) ≤ G := by
  let xs := (ramseyPoints p M f).sort (· ≤ ·)
  have hmem (y : ℝ) : y ∈ xs ↔ ∃ k < M, ramseyResidue p (f k) = y := by
    simp only [xs, Finset.mem_sort, ramseyPoints, Finset.mem_image, Finset.mem_range]
  have hs : xs.Pairwise (· ≤ ·) :=
    (ramseyPoints p M f).pairwise_sort (· ≤ ·)
  change ramseyListGap p xs ≤ G
  cases hxs : xs with
  | nil =>
    have h := (hmem _).mpr ⟨0, hM, rfl⟩
    simp [hxs] at h
  | cons a tail =>
    apply ramseyListGap_le_of_cover hp hG a tail (hxs ▸ hs)
    · intro y hy
      have hy' : y ∈ xs := hxs.symm ▸ hy
      obtain ⟨k, _, rfl⟩ := (hmem _).mp hy'
      exact ramseyResidue_bounds hp _
    · intro x
      obtain ⟨k, hk, n, hxy, hyG⟩ := hcover x
      have hr := (hmem _).mpr ⟨k, hk, rfl⟩
      refine ⟨ramseyResidue p (f k), hxs ▸ hr, n + ⌊f k / p⌋, ?_, ?_⟩
      · unfold ramseyResidue
        push_cast
        linarith
      · unfold ramseyResidue
        push_cast
        linarith

private theorem ramseyCircleGap_eq_points (p : ℝ) (M : ℕ) (u β : ℝ) :
    ramseyCircleGap p M u β =
      ramseyListGap p ((ramseyPoints p M (fun k => -u*(k : ℝ)^2-β*k)).sort (· ≤ ·)) := by
  classical
  simp only [ramseyCircleGap, ramseyListGap, ramseyAdjacentGaps, ramseyPoints, Finset.bind_def,
    Finset.pure_def, Finset.sup_singleton_apply, Finset.image_image, Function.comp_def]

private theorem ramseyCircleGap_le {p : ℝ} (hp : 0 < p) {M : ℕ} (hM : 0 < M) (u β : ℝ) :
    ramseyCircleGap p M u β ≤ p := by
  rw [ramseyCircleGap_eq_points]
  apply ramseyPoints_bound_of_coverage hp hp.le hM
  intro x
  let n : ℤ := ⌊x / p⌋
  have h := ramseyResidue_bounds hp x
  change 0 ≤ x - (n : ℝ) * p ∧ x - (n : ℝ) * p < p at h
  refine ⟨0, hM, n+1, ?_, ?_⟩ <;> push_cast <;> simp <;> linarith [h.1, h.2]

private theorem ramseyPoints_perturb {p D c : ℝ} (hp : 0 < p) (hD : 0 ≤ D)
    {M : ℕ} (hM : 0 < M) (f g : ℕ → ℝ)
    (hshift : ∀ k < M, c ≤ g k-f k ∧ g k-f k ≤ c+D) :
    ramseyListGap p ((ramseyPoints p M g).sort (· ≤ ·)) ≤
      ramseyListGap p ((ramseyPoints p M f).sort (· ≤ ·)) + D := by
  let G := ramseyListGap p ((ramseyPoints p M f).sort (· ≤ ·))
  have hG : 0 ≤ G := ((ramseyListGap_le_iff _ _ G).mp le_rfl).1
  apply ramseyPoints_bound_of_coverage hp (add_nonneg hG hD) hM
  intro x
  obtain ⟨k, hk, n, hxy, hyG⟩ := ramseyPoints_coverage hp hM f (x-c)
  have h := hshift k hk
  exact ⟨k, hk, n, by linarith [h.1], by linarith [h.2]⟩

private theorem ramseyMaxGap_le_add {p : ℝ} (hp : 0 < p) {M : ℕ} (hM : 0 < M)
    (u v : ℝ) :
    ramseyMaxGap p M v ≤ ramseyMaxGap p M u + (((M-1)^2/4 : ℕ) : ℝ)*|v-u| := by
  let N := M-1
  let C : ℝ := ((N^2/4 : ℕ) : ℝ)
  let δ := v-u
  let D := C * |δ|
  have hC : 0 ≤ C := by positivity
  have hD : 0 ≤ D := mul_nonneg hC (abs_nonneg δ)
  have hupper : BddAbove (Set.range fun β : ℝ => ramseyCircleGap p M u β) :=
    ⟨p, by rintro _ ⟨β,rfl⟩; exact ramseyCircleGap_le hp hM u β⟩
  change sSup (Set.range fun β : ℝ => ramseyCircleGap p M v β) ≤ ramseyMaxGap p M u + D
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨β,rfl⟩
  let βu := β + δ*(N : ℝ)
  let f : ℕ → ℝ := fun k => -u*(k : ℝ)^2-βu*k
  let g : ℕ → ℝ := fun k => -v*(k : ℝ)^2-β*k
  have findShift : ∃ c : ℝ, ∀ k < M, c ≤ g k - f k ∧ g k - f k ≤ c+D := by
    have hindex (k : ℕ) (hk : k < M) :
        0 ≤ (k : ℝ)*((N : ℝ)-k) ∧ (k : ℝ)*((N : ℝ)-k) ≤ C := by
      have hkN : k ≤ N := by dsimp [N]; omega
      rw [← Nat.cast_sub hkN]
      refine ⟨by positivity, ?_⟩
      dsimp only [C]
      exact_mod_cast ramseyCenteredIndex_bound hkN
    have hcalc (k : ℕ) : g k - f k = δ * ((k : ℝ)*((N : ℝ)-k)) := by
      dsimp [f, g, βu, δ]
      ring
    by_cases hδ : 0 ≤ δ
    · refine ⟨0, fun k hk => ?_⟩
      rw [hcalc, zero_add]
      obtain ⟨hlo,hhi⟩ := hindex k hk
      refine ⟨mul_nonneg hδ hlo, ?_⟩
      dsimp only [D]
      rw [abs_of_nonneg hδ, mul_comm C]
      exact mul_le_mul_of_nonneg_left hhi hδ
    · refine ⟨-D, fun k hk => ?_⟩
      rw [hcalc, neg_add_cancel]
      obtain ⟨hlo,hhi⟩ := hindex k hk
      have hδ' := le_of_not_ge hδ
      refine ⟨?_, mul_nonpos_of_nonpos_of_nonneg hδ' hlo⟩
      dsimp only [D]
      rw [abs_of_nonpos hδ', mul_neg, neg_neg, mul_comm C]
      exact mul_le_mul_of_nonpos_left hhi hδ'
  obtain ⟨c,hc⟩ := findShift
  have hgap := ramseyPoints_perturb hp hD hM f g hc
  change ramseyCircleGap p M v β ≤ ramseyMaxGap p M u + D
  calc
    ramseyCircleGap p M v β ≤ ramseyCircleGap p M u βu + D := by
      rw [ramseyCircleGap_eq_points p M v β, ramseyCircleGap_eq_points p M u βu]
      exact hgap
    _ ≤ ramseyMaxGap p M u + D := by
      exact add_le_add_left (le_csSup hupper ⟨βu, rfl⟩) D


private def ramseyLiftCover (p q cap : ℝ) (count : ℕ) : Prop :=
  ∀ β x : ℝ, ∃ k : Fin count, ∃ z : ℤ,
    x < -q * (k.val : ℝ)^2 - β*k.val + (z : ℝ)*p ∧
    -q * (k.val : ℝ)^2 - β*k.val + (z : ℝ)*p ≤ x + cap


private def ramseyLiftValue {count : ℕ} (p q β : ℝ) (a : Fin count × ℤ) : ℝ :=
  -q * (a.1.val : ℝ)^2 - β * a.1.val + (a.2 : ℝ) * p

private theorem ramseyLift_pathHit {count : ℕ} (f : Fin count × ℤ → ℝ) (cap x : ℝ)
    (start : Fin count × ℤ) (path : List (Fin count × ℤ))
    (hPath : (start :: path).IsChain (fun a b => f b - f a ≤ cap))
    (hStart : f start ≤ x) (hLast : x < f ((start :: path).getLast (by simp))) :
    ∃ a ∈ start :: path, x < f a ∧ f a ≤ x+cap := by
  induction path generalizing start with
  | nil => simp at hLast; linarith
  | cons next rest ih =>
    rw [List.isChain_cons_cons] at hPath
    by_cases hNext : x < f next
    · exact ⟨next, by simp, hNext, by linarith [hPath.1]⟩
    · have hLast' : x < f ((next :: rest).getLast (by simp)) := by simpa using hLast
      obtain ⟨a, ha, ha₁, ha₂⟩ := ih next hPath.2 (le_of_not_gt hNext) hLast'
      exact ⟨a, List.mem_cons_of_mem _ ha, ha₁, ha₂⟩

private theorem ramseyLift_gap_between {count : ℕ} {p q β l u cap : ℝ}
    (hlo : l ≤ β) (hhi : β ≤ u) (a b : Fin count × ℤ)
    (hL : ramseyLiftValue p q l b - ramseyLiftValue p q l a ≤ cap)
    (hU : ramseyLiftValue p q u b - ramseyLiftValue p q u a ≤ cap) :
    ramseyLiftValue p q β b - ramseyLiftValue p q β a ≤ cap := by
  let s : ℝ := (a.1.val : ℝ) - b.1.val
  have h_affine (z : ℝ) :
      ramseyLiftValue p q β b - ramseyLiftValue p q β a =
      ramseyLiftValue p q z b - ramseyLiftValue p q z a + (β-z)*s := by
    unfold ramseyLiftValue s
    ring
  rcases le_or_gt 0 s with hs | hs
  · rw [h_affine u]
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hhi) hs
    linarith
  · rw [h_affine l]
    have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) hs.le
    linarith

private theorem ramseyLift_between {count : ℕ} {p q β l u cap : ℝ}
    (hlo : l ≤ β) (hhi : β ≤ u) (path : List (Fin count × ℤ))
    (hL : path.IsChain (fun a b => ramseyLiftValue p q l b - ramseyLiftValue p q l a ≤ cap))
    (hU : path.IsChain (fun a b => ramseyLiftValue p q u b - ramseyLiftValue p q u a ≤ cap)) :
    path.IsChain (fun a b => ramseyLiftValue p q β b - ramseyLiftValue p q β a ≤ cap) := by
  induction path with
  | nil => simp
  | cons a path ih =>
    cases path with
    | nil => simp
    | cons b rest =>
      rw [List.isChain_cons_cons] at hL hU ⊢
      exact ⟨ramseyLift_gap_between hlo hhi a b hL.1 hU.1, ih hL.2 hU.2⟩


private structure RamseyCell (count : ℕ) where
  upper : ℚ
  interior : List (Fin count × ℤ)

private def ramseyCellPath {count : ℕ} (zero : Fin count) (c : RamseyCell count) :
    List (Fin count × ℤ) := (zero,0) :: (c.interior ++ [(zero,1)])

private def ramseyRatLift {count : ℕ} (p q β : ℚ) (a : Fin count × ℤ) : ℚ :=
  -q * (a.1.val : ℚ)^2 - β * a.1.val + (a.2 : ℚ) * p

private def ramseyEdgeCheck {count : ℕ} (p q cap β : ℚ) :
    List (Fin count × ℤ) → Bool
  | a :: b :: xs =>
    decide (ramseyRatLift p q β b - ramseyRatLift p q β a ≤ cap) &&
      ramseyEdgeCheck p q cap β (b :: xs)
  | _ => true

private theorem ramseyEdgeCheck_sound {count : ℕ} {p q cap β : ℚ}
    {path : List (Fin count × ℤ)} (h : ramseyEdgeCheck p q cap β path = true) :
    path.IsChain (fun a b => ramseyLiftValue p q β b - ramseyLiftValue p q β a ≤ (cap : ℝ)) := by
  induction path with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      rw [List.isChain_cons_cons]
      simp only [ramseyEdgeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      have hgap := h.1
      have hcast : ((ramseyRatLift p q β b - ramseyRatLift p q β a : ℚ) : ℝ) ≤
          (cap : ℝ) := by exact_mod_cast hgap
      refine ⟨?_, ih h.2⟩
      simpa only [ramseyRatLift, ramseyLiftValue, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul,
        Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast, Rat.cast_add] using hcast

private def ramseyCellCheck {count : ℕ} (p q cap upper : ℚ) (zero : Fin count) :
    ℚ → List (RamseyCell count) → Bool
  | lower, [] => decide (lower = upper)
  | lower, c :: cs =>
    ramseyEdgeCheck p q cap lower (ramseyCellPath zero c) &&
      ramseyEdgeCheck p q cap c.upper (ramseyCellPath zero c) &&
      ramseyCellCheck p q cap upper zero c.upper cs

private theorem ramseyCellCheck_append {count : ℕ} {p q cap lower middle upper : ℚ}
    {zero : Fin count} {left right : List (RamseyCell count)}
    (hL : ramseyCellCheck p q cap middle zero lower left = true)
    (hR : ramseyCellCheck p q cap upper zero middle right = true) :
    ramseyCellCheck p q cap upper zero lower (left ++ right) = true := by
  induction left generalizing lower with
  | nil =>
    have h : lower = middle := by simpa [ramseyCellCheck] using hL
    subst lower
    exact hR
  | cons c cs ih =>
    simp only [List.cons_append, ramseyCellCheck, Bool.and_eq_true] at hL ⊢
    exact ⟨hL.1, ih hL.2⟩

private theorem ramseyCellAt {count : ℕ} {p q cap lower : ℚ} (zero : Fin count)
    {cs : List (RamseyCell count)} (hc : ramseyCellCheck p q cap p zero lower cs = true)
    {β : ℝ} (hblo : (lower : ℝ) ≤ β) (hbhi : β < (p : ℝ)) :
    ∃ c : RamseyCell count,
      (ramseyCellPath zero c).IsChain
        (fun a b => ramseyLiftValue p q β b - ramseyLiftValue p q β a ≤ (cap : ℝ)) := by
  induction cs generalizing lower with
  | nil =>
    have he : lower = p := by simpa [ramseyCellCheck] using hc
    subst lower
    exact (not_lt_of_ge hblo hbhi).elim
  | cons c cs ih =>
    simp only [ramseyCellCheck, Bool.and_eq_true] at hc
    by_cases h : β ≤ (c.upper : ℝ)
    · refine ⟨c, ramseyLift_between hblo h _ ?_ ?_⟩
      · exact ramseyEdgeCheck_sound hc.1.1
      · exact ramseyEdgeCheck_sound hc.1.2
    · exact ih hc.2 (le_of_not_ge h)

private theorem ramseyLiftCover_of_cells {count : ℕ} {p q cap : ℚ} (hp : (0:ℚ) < p)
    (zero : Fin count) (hz : zero.val = 0) {cs : List (RamseyCell count)}
    (hcert : ramseyCellCheck p q cap p zero 0 cs = true) :
    ramseyLiftCover p q cap count := by
  intro β x
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let v : ℤ := ⌊β / (p : ℝ)⌋
  let b : ℝ := β - (v : ℝ)*p
  let w : ℤ := ⌊x / (p : ℝ)⌋
  let r : ℝ := x - (w : ℝ)*p
  have hb₀ : (0 : ℝ) ≤ b := Int.sub_floor_div_mul_nonneg _ hpR
  have hbp : b < p := Int.sub_floor_div_mul_lt _ hpR
  have hr₀ : (0 : ℝ) ≤ r := Int.sub_floor_div_mul_nonneg _ hpR
  have hrp : r < p := Int.sub_floor_div_mul_lt _ hpR
  obtain ⟨cell,hcell⟩ := ramseyCellAt zero hcert (by simpa using hb₀) hbp
  have hlo : ramseyLiftValue p q b (zero, 0) ≤ r := by
    simpa [ramseyLiftValue, hz] using hr₀
  have hhi : r < ramseyLiftValue p q b
      (((zero,0) :: (cell.interior ++ [(zero,1)])).getLast (by simp)) := by
    simpa [ramseyLiftValue, hz] using hrp
  obtain ⟨⟨k,z⟩,_,h₁,h₂⟩ :=
    ramseyLift_pathHit (ramseyLiftValue p q b) cap r (zero,0) _ hcell hlo hhi
  refine ⟨k,z+v*(k.val : ℤ)+w, ?_, ?_⟩
  · dsimp [ramseyLiftValue, r, b] at h₁
    push_cast
    nlinarith
  · dsimp [ramseyLiftValue, r, b] at h₂
    push_cast
    nlinarith


private theorem ramseyBound_of_numericCover (p q cap : ℚ) (m : ℕ)
    (hp : (0 : ℝ) < p) (hm : 0 < m) (hc : (0 : ℝ) ≤ cap)
    (hcover : ramseyLiftCover p q cap m) :
    ramseyMaxGap p m q ≤ cap := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨β,rfl⟩
  change ramseyCircleGap p m q β ≤ cap
  rw [ramseyCircleGap_eq_points]
  apply ramseyPoints_bound_of_coverage hp hc hm
  intro x
  obtain ⟨k,z,hu,hv⟩ := hcover β x
  exact ⟨k.val,k.isLt,z,hu,hv⟩

private def ramseyCells21Part0 : List (RamseyCell 21) := [
  ⟨(1/10), [(⟨18, by decide⟩,3), (⟨10, by decide⟩,1), (⟨14, by decide⟩,2), (⟨9, by decide⟩,1), (⟨20, by decide⟩,4), (⟨17, by decide⟩,3), (⟨8, by decide⟩,1), (⟨13, by decide⟩,2), (⟨7, by decide⟩,1), (⟨16, by decide⟩,3), (⟨6, by decide⟩,1), (⟨12, by decide⟩,2), (⟨19, by decide⟩,4), (⟨5, by decide⟩,1), (⟨4, by decide⟩,1), (⟨11, by decide⟩,2), (⟨3, by decide⟩,1), (⟨15, by decide⟩,3), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1)]⟩,
  ⟨(3/26), [(⟨10, by decide⟩,1), (⟨14, by decide⟩,2), (⟨9, by decide⟩,1), (⟨20, by decide⟩,4), (⟨17, by decide⟩,3), (⟨8, by decide⟩,1), (⟨13, by decide⟩,2), (⟨7, by decide⟩,1), (⟨16, by decide⟩,3), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨19, by decide⟩,4), (⟨5, by decide⟩,1), (⟨4, by decide⟩,1), (⟨11, by decide⟩,2), (⟨15, by decide⟩,3), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨18, by decide⟩,4)]⟩,
  ⟨(21/170), [(⟨10, by decide⟩,1), (⟨14, by decide⟩,2), (⟨9, by decide⟩,1), (⟨20, by decide⟩,4), (⟨17, by decide⟩,3), (⟨8, by decide⟩,1), (⟨13, by decide⟩,2), (⟨7, by decide⟩,1), (⟨16, by decide⟩,3), (⟨12, by decide⟩,2), (⟨19, by decide⟩,4), (⟨6, by decide⟩,1), (⟨5, by decide⟩,1), (⟨4, by decide⟩,1), (⟨11, by decide⟩,2), (⟨15, by decide⟩,3), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨18, by decide⟩,4)]⟩,
  ⟨(9/70), [(⟨10, by decide⟩,1), (⟨14, by decide⟩,2), (⟨9, by decide⟩,1), (⟨20, by decide⟩,4), (⟨17, by decide⟩,3), (⟨8, by decide⟩,1), (⟨13, by decide⟩,2), (⟨7, by decide⟩,1), (⟨16, by decide⟩,3), (⟨12, by decide⟩,2), (⟨19, by decide⟩,4), (⟨6, by decide⟩,1), (⟨5, by decide⟩,1), (⟨4, by decide⟩,1), (⟨11, by decide⟩,2), (⟨15, by decide⟩,3), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨18, by decide⟩,4), (⟨1, by decide⟩,1)]⟩,
  ⟨(3/16), [(⟨10, by decide⟩,1), (⟨14, by decide⟩,2), (⟨9, by decide⟩,1), (⟨20, by decide⟩,4), (⟨17, by decide⟩,3), (⟨8, by decide⟩,1), (⟨13, by decide⟩,2), (⟨7, by decide⟩,1), (⟨16, by decide⟩,3), (⟨19, by decide⟩,4), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨5, by decide⟩,1), (⟨4, by decide⟩,1), (⟨11, by decide⟩,2), (⟨15, by decide⟩,3), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨18, by decide⟩,4), (⟨1, by decide⟩,1)]⟩,
  ⟨(3/14), [(⟨10, by decide⟩,1), (⟨14, by decide⟩,2), (⟨9, by decide⟩,1), (⟨20, by decide⟩,4), (⟨17, by decide⟩,3), (⟨8, by decide⟩,1), (⟨13, by decide⟩,2), (⟨7, by decide⟩,1), (⟨16, by decide⟩,3), (⟨19, by decide⟩,4), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨5, by decide⟩,1), (⟨4, by decide⟩,1), (⟨11, by decide⟩,2), (⟨15, by decide⟩,3), (⟨3, by decide⟩,1), (⟨18, by decide⟩,4), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1)]⟩,
  ⟨(3/10), [(⟨10, by decide⟩,1), (⟨14, by decide⟩,2), (⟨9, by decide⟩,1), (⟨20, by decide⟩,4), (⟨17, by decide⟩,3), (⟨8, by decide⟩,1), (⟨13, by decide⟩,2), (⟨7, by decide⟩,1), (⟨16, by decide⟩,3), (⟨19, by decide⟩,4), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨5, by decide⟩,1), (⟨11, by decide⟩,2), (⟨4, by decide⟩,1), (⟨15, by decide⟩,3), (⟨3, by decide⟩,1), (⟨18, by decide⟩,4), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1)]⟩,
  ⟨(11/30), [(⟨14, by decide⟩,2), (⟨20, by decide⟩,4), (⟨9, by decide⟩,1), (⟨17, by decide⟩,3), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨7, by decide⟩,1), (⟨16, by decide⟩,3), (⟨19, by decide⟩,4), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨5, by decide⟩,1), (⟨11, by decide⟩,2), (⟨15, by decide⟩,3), (⟨4, by decide⟩,1), (⟨18, by decide⟩,4), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨10, by decide⟩,2)]⟩,
  ⟨(13/30), [(⟨14, by decide⟩,2), (⟨20, by decide⟩,4), (⟨9, by decide⟩,1), (⟨17, by decide⟩,3), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨7, by decide⟩,1), (⟨16, by decide⟩,3), (⟨19, by decide⟩,4), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨5, by decide⟩,1), (⟨11, by decide⟩,2), (⟨15, by decide⟩,3), (⟨4, by decide⟩,1), (⟨18, by decide⟩,4), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨10, by decide⟩,2), (⟨1, by decide⟩,1)]⟩,
  ⟨(9/20), [(⟨14, by decide⟩,2), (⟨20, by decide⟩,4), (⟨9, by decide⟩,1), (⟨17, by decide⟩,3), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨16, by decide⟩,3), (⟨7, by decide⟩,1), (⟨19, by decide⟩,4), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨5, by decide⟩,1), (⟨11, by decide⟩,2), (⟨15, by decide⟩,3), (⟨4, by decide⟩,1), (⟨18, by decide⟩,4), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨10, by decide⟩,2), (⟨1, by decide⟩,1)]⟩
]
private theorem ramseyCells21Part0_checked :
    ramseyCellCheck 33 (3/10) (45/7) (9/20) (⟨0, by decide⟩ : Fin 21) 0
      ramseyCells21Part0 = true := by decide +kernel

private def ramseyCells21Part1 : List (RamseyCell 21) := [
  ⟨(33/70), [(⟨14, by decide⟩,2), (⟨20, by decide⟩,4), (⟨17, by decide⟩,3), (⟨9, by decide⟩,1), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨16, by decide⟩,3), (⟨19, by decide⟩,4), (⟨7, by decide⟩,1), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨5, by decide⟩,1), (⟨15, by decide⟩,3), (⟨11, by decide⟩,2), (⟨4, by decide⟩,1), (⟨18, by decide⟩,4), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨10, by decide⟩,2), (⟨1, by decide⟩,1)]⟩,
  ⟨(1/2), [(⟨14, by decide⟩,2), (⟨20, by decide⟩,4), (⟨17, by decide⟩,3), (⟨9, by decide⟩,1), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨16, by decide⟩,3), (⟨19, by decide⟩,4), (⟨7, by decide⟩,1), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨5, by decide⟩,1), (⟨15, by decide⟩,3), (⟨11, by decide⟩,2), (⟨18, by decide⟩,4), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨10, by decide⟩,2), (⟨1, by decide⟩,1)]⟩,
  ⟨(18/35), [(⟨14, by decide⟩,2), (⟨20, by decide⟩,4), (⟨17, by decide⟩,3), (⟨9, by decide⟩,1), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨7, by decide⟩,1), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨5, by decide⟩,1), (⟨15, by decide⟩,3), (⟨11, by decide⟩,2), (⟨18, by decide⟩,4), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨10, by decide⟩,2), (⟨1, by decide⟩,1)]⟩,
  ⟨(21/40), [(⟨20, by decide⟩,4), (⟨17, by decide⟩,3), (⟨9, by decide⟩,1), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨7, by decide⟩,1), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨5, by decide⟩,1), (⟨15, by decide⟩,3), (⟨11, by decide⟩,2), (⟨18, by decide⟩,4), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨10, by decide⟩,2), (⟨1, by decide⟩,1), (⟨14, by decide⟩,3)]⟩,
  ⟨(15/26), [(⟨20, by decide⟩,4), (⟨17, by decide⟩,3), (⟨9, by decide⟩,1), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨7, by decide⟩,1), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨5, by decide⟩,1), (⟨15, by decide⟩,3), (⟨11, by decide⟩,2), (⟨18, by decide⟩,4), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨10, by decide⟩,2), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨14, by decide⟩,3)]⟩,
  ⟨(3/5), [(⟨20, by decide⟩,4), (⟨17, by decide⟩,3), (⟨9, by decide⟩,1), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨7, by decide⟩,1), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨5, by decide⟩,1), (⟨15, by decide⟩,3), (⟨11, by decide⟩,2), (⟨18, by decide⟩,4), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨10, by decide⟩,2), (⟨2, by decide⟩,1), (⟨14, by decide⟩,3), (⟨1, by decide⟩,1)]⟩,
  ⟨(123/190), [(⟨17, by decide⟩,3), (⟨9, by decide⟩,1), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨7, by decide⟩,1), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨15, by decide⟩,3), (⟨5, by decide⟩,1), (⟨11, by decide⟩,2), (⟨18, by decide⟩,4), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨10, by decide⟩,2), (⟨2, by decide⟩,1), (⟨14, by decide⟩,3), (⟨1, by decide⟩,1), (⟨20, by decide⟩,5)]⟩,
  ⟨(7/10), [(⟨17, by decide⟩,3), (⟨9, by decide⟩,1), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨7, by decide⟩,1), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨15, by decide⟩,3), (⟨5, by decide⟩,1), (⟨11, by decide⟩,2), (⟨18, by decide⟩,4), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨10, by decide⟩,2), (⟨2, by decide⟩,1), (⟨14, by decide⟩,3), (⟨20, by decide⟩,5), (⟨1, by decide⟩,1)]⟩,
  ⟨(93/130), [(⟨17, by decide⟩,3), (⟨9, by decide⟩,1), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨7, by decide⟩,1), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨15, by decide⟩,3), (⟨11, by decide⟩,2), (⟨5, by decide⟩,1), (⟨18, by decide⟩,4), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨10, by decide⟩,2), (⟨14, by decide⟩,3), (⟨2, by decide⟩,1), (⟨20, by decide⟩,5), (⟨1, by decide⟩,1)]⟩,
  ⟨(123/170), [(⟨17, by decide⟩,3), (⟨9, by decide⟩,1), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨7, by decide⟩,1), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨15, by decide⟩,3), (⟨11, by decide⟩,2), (⟨18, by decide⟩,4), (⟨5, by decide⟩,1), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨10, by decide⟩,2), (⟨14, by decide⟩,3), (⟨2, by decide⟩,1), (⟨20, by decide⟩,5), (⟨1, by decide⟩,1)]⟩
]
private theorem ramseyCells21Part1_checked :
    ramseyCellCheck 33 (3/10) (45/7) (123/170) (⟨0, by decide⟩ : Fin 21) (9/20)
      ramseyCells21Part1 = true := by decide +kernel

private def ramseyCells21Part2 : List (RamseyCell 21) := [
  ⟨(51/70), [(⟨9, by decide⟩,1), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨7, by decide⟩,1), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨15, by decide⟩,3), (⟨11, by decide⟩,2), (⟨18, by decide⟩,4), (⟨5, by decide⟩,1), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨10, by decide⟩,2), (⟨14, by decide⟩,3), (⟨2, by decide⟩,1), (⟨20, by decide⟩,5), (⟨1, by decide⟩,1), (⟨17, by decide⟩,4)]⟩,
  ⟨(11/15), [(⟨9, by decide⟩,1), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨7, by decide⟩,1), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨15, by decide⟩,3), (⟨18, by decide⟩,4), (⟨11, by decide⟩,2), (⟨5, by decide⟩,1), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨10, by decide⟩,2), (⟨14, by decide⟩,3), (⟨2, by decide⟩,1), (⟨20, by decide⟩,5), (⟨1, by decide⟩,1), (⟨17, by decide⟩,4)]⟩,
  ⟨(63/80), [(⟨9, by decide⟩,1), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨7, by decide⟩,1), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨15, by decide⟩,3), (⟨18, by decide⟩,4), (⟨11, by decide⟩,2), (⟨5, by decide⟩,1), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨10, by decide⟩,2), (⟨14, by decide⟩,3), (⟨20, by decide⟩,5), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨17, by decide⟩,4)]⟩,
  ⟨(4/5), [(⟨9, by decide⟩,1), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨7, by decide⟩,1), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨15, by decide⟩,3), (⟨18, by decide⟩,4), (⟨11, by decide⟩,2), (⟨5, by decide⟩,1), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨10, by decide⟩,2), (⟨14, by decide⟩,3), (⟨20, by decide⟩,5), (⟨2, by decide⟩,1), (⟨17, by decide⟩,4), (⟨1, by decide⟩,1)]⟩,
  ⟨(57/70), [(⟨9, by decide⟩,1), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨7, by decide⟩,1), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨15, by decide⟩,3), (⟨18, by decide⟩,4), (⟨11, by decide⟩,2), (⟨5, by decide⟩,1), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨10, by decide⟩,2), (⟨20, by decide⟩,5), (⟨14, by decide⟩,3), (⟨2, by decide⟩,1), (⟨17, by decide⟩,4), (⟨1, by decide⟩,1)]⟩,
  ⟨(147/170), [(⟨9, by decide⟩,1), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨7, by decide⟩,1), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨15, by decide⟩,3), (⟨18, by decide⟩,4), (⟨11, by decide⟩,2), (⟨5, by decide⟩,1), (⟨4, by decide⟩,1), (⟨10, by decide⟩,2), (⟨3, by decide⟩,1), (⟨20, by decide⟩,5), (⟨14, by decide⟩,3), (⟨2, by decide⟩,1), (⟨17, by decide⟩,4), (⟨1, by decide⟩,1)]⟩,
  ⟨(9/10), [(⟨9, by decide⟩,1), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨7, by decide⟩,1), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨15, by decide⟩,3), (⟨18, by decide⟩,4), (⟨11, by decide⟩,2), (⟨5, by decide⟩,1), (⟨4, by decide⟩,1), (⟨10, by decide⟩,2), (⟨20, by decide⟩,5), (⟨3, by decide⟩,1), (⟨14, by decide⟩,3), (⟨2, by decide⟩,1), (⟨17, by decide⟩,4), (⟨1, by decide⟩,1)]⟩,
  ⟨(29/30), [(⟨9, by decide⟩,1), (⟨13, by decide⟩,2), (⟨19, by decide⟩,4), (⟨8, by decide⟩,1), (⟨16, by decide⟩,3), (⟨12, by decide⟩,2), (⟨7, by decide⟩,1), (⟨6, by decide⟩,1), (⟨15, by decide⟩,3), (⟨18, by decide⟩,4), (⟨11, by decide⟩,2), (⟨5, by decide⟩,1), (⟨4, by decide⟩,1), (⟨20, by decide⟩,5), (⟨10, by decide⟩,2), (⟨14, by decide⟩,3), (⟨3, by decide⟩,1), (⟨17, by decide⟩,4), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1)]⟩,
  ⟨(31/30), [(⟨13, by decide⟩,2), (⟨19, by decide⟩,4), (⟨8, by decide⟩,1), (⟨16, by decide⟩,3), (⟨12, by decide⟩,2), (⟨7, by decide⟩,1), (⟨6, by decide⟩,1), (⟨15, by decide⟩,3), (⟨18, by decide⟩,4), (⟨11, by decide⟩,2), (⟨5, by decide⟩,1), (⟨4, by decide⟩,1), (⟨20, by decide⟩,5), (⟨10, by decide⟩,2), (⟨14, by decide⟩,3), (⟨3, by decide⟩,1), (⟨17, by decide⟩,4), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨9, by decide⟩,2)]⟩,
  ⟨(21/20), [(⟨13, by decide⟩,2), (⟨19, by decide⟩,4), (⟨8, by decide⟩,1), (⟨16, by decide⟩,3), (⟨12, by decide⟩,2), (⟨7, by decide⟩,1), (⟨15, by decide⟩,3), (⟨6, by decide⟩,1), (⟨18, by decide⟩,4), (⟨11, by decide⟩,2), (⟨5, by decide⟩,1), (⟨4, by decide⟩,1), (⟨20, by decide⟩,5), (⟨10, by decide⟩,2), (⟨14, by decide⟩,3), (⟨3, by decide⟩,1), (⟨17, by decide⟩,4), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨9, by decide⟩,2)]⟩
]
private theorem ramseyCells21Part2_checked :
    ramseyCellCheck 33 (3/10) (45/7) (21/20) (⟨0, by decide⟩ : Fin 21) (123/170)
      ramseyCells21Part2 = true := by decide +kernel

private def ramseyCells21Part3 : List (RamseyCell 21) := [
  ⟨(15/14), [(⟨13, by decide⟩,2), (⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨7, by decide⟩,1), (⟨15, by decide⟩,3), (⟨18, by decide⟩,4), (⟨6, by decide⟩,1), (⟨11, by decide⟩,2), (⟨5, by decide⟩,1), (⟨20, by decide⟩,5), (⟨4, by decide⟩,1), (⟨14, by decide⟩,3), (⟨10, by decide⟩,2), (⟨3, by decide⟩,1), (⟨17, by decide⟩,4), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨9, by decide⟩,2)]⟩,
  ⟨(11/10), [(⟨13, by decide⟩,2), (⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨7, by decide⟩,1), (⟨15, by decide⟩,3), (⟨18, by decide⟩,4), (⟨6, by decide⟩,1), (⟨11, by decide⟩,2), (⟨5, by decide⟩,1), (⟨20, by decide⟩,5), (⟨4, by decide⟩,1), (⟨14, by decide⟩,3), (⟨10, by decide⟩,2), (⟨17, by decide⟩,4), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨9, by decide⟩,2)]⟩,
  ⟨(9/8), [(⟨13, by decide⟩,2), (⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨7, by decide⟩,1), (⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨6, by decide⟩,1), (⟨11, by decide⟩,2), (⟨5, by decide⟩,1), (⟨20, by decide⟩,5), (⟨4, by decide⟩,1), (⟨14, by decide⟩,3), (⟨10, by decide⟩,2), (⟨17, by decide⟩,4), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨9, by decide⟩,2)]⟩,
  ⟨(153/130), [(⟨13, by decide⟩,2), (⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨7, by decide⟩,1), (⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨6, by decide⟩,1), (⟨11, by decide⟩,2), (⟨5, by decide⟩,1), (⟨20, by decide⟩,5), (⟨4, by decide⟩,1), (⟨14, by decide⟩,3), (⟨10, by decide⟩,2), (⟨17, by decide⟩,4), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨9, by decide⟩,2), (⟨1, by decide⟩,1)]⟩,
  ⟨(6/5), [(⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨7, by decide⟩,1), (⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨6, by decide⟩,1), (⟨11, by decide⟩,2), (⟨5, by decide⟩,1), (⟨20, by decide⟩,5), (⟨4, by decide⟩,1), (⟨14, by decide⟩,3), (⟨10, by decide⟩,2), (⟨17, by decide⟩,4), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨9, by decide⟩,2), (⟨1, by decide⟩,1), (⟨13, by decide⟩,3)]⟩,
  ⟨(237/190), [(⟨19, by decide⟩,4), (⟨16, by decide⟩,3), (⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨7, by decide⟩,1), (⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨6, by decide⟩,1), (⟨11, by decide⟩,2), (⟨5, by decide⟩,1), (⟨20, by decide⟩,5), (⟨14, by decide⟩,3), (⟨4, by decide⟩,1), (⟨10, by decide⟩,2), (⟨17, by decide⟩,4), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨9, by decide⟩,2), (⟨1, by decide⟩,1), (⟨13, by decide⟩,3)]⟩,
  ⟨(13/10), [(⟨16, by decide⟩,3), (⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨7, by decide⟩,1), (⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨6, by decide⟩,1), (⟨11, by decide⟩,2), (⟨5, by decide⟩,1), (⟨20, by decide⟩,5), (⟨14, by decide⟩,3), (⟨4, by decide⟩,1), (⟨10, by decide⟩,2), (⟨17, by decide⟩,4), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨9, by decide⟩,2), (⟨1, by decide⟩,1), (⟨13, by decide⟩,3), (⟨19, by decide⟩,5)]⟩,
  ⟨(171/130), [(⟨16, by decide⟩,3), (⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨7, by decide⟩,1), (⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨6, by decide⟩,1), (⟨11, by decide⟩,2), (⟨20, by decide⟩,5), (⟨5, by decide⟩,1), (⟨14, by decide⟩,3), (⟨10, by decide⟩,2), (⟨4, by decide⟩,1), (⟨17, by decide⟩,4), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨9, by decide⟩,2), (⟨13, by decide⟩,3), (⟨1, by decide⟩,1), (⟨19, by decide⟩,5)]⟩,
  ⟨(93/70), [(⟨16, by decide⟩,3), (⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨7, by decide⟩,1), (⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨6, by decide⟩,1), (⟨11, by decide⟩,2), (⟨20, by decide⟩,5), (⟨5, by decide⟩,1), (⟨14, by decide⟩,3), (⟨10, by decide⟩,2), (⟨17, by decide⟩,4), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨9, by decide⟩,2), (⟨13, by decide⟩,3), (⟨1, by decide⟩,1), (⟨19, by decide⟩,5)]⟩,
  ⟨(4/3), [(⟨16, by decide⟩,3), (⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨7, by decide⟩,1), (⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨6, by decide⟩,1), (⟨11, by decide⟩,2), (⟨20, by decide⟩,5), (⟨5, by decide⟩,1), (⟨14, by decide⟩,3), (⟨17, by decide⟩,4), (⟨10, by decide⟩,2), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨9, by decide⟩,2), (⟨13, by decide⟩,3), (⟨1, by decide⟩,1), (⟨19, by decide⟩,5)]⟩
]
private theorem ramseyCells21Part3_checked :
    ramseyCellCheck 33 (3/10) (45/7) (4/3) (⟨0, by decide⟩ : Fin 21) (21/20)
      ramseyCells21Part3 = true := by decide +kernel

private def ramseyCells21Part4 : List (RamseyCell 21) := [
  ⟨(111/80), [(⟨16, by decide⟩,3), (⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨7, by decide⟩,1), (⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨6, by decide⟩,1), (⟨11, by decide⟩,2), (⟨20, by decide⟩,5), (⟨5, by decide⟩,1), (⟨14, by decide⟩,3), (⟨17, by decide⟩,4), (⟨10, by decide⟩,2), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨9, by decide⟩,2), (⟨13, by decide⟩,3), (⟨19, by decide⟩,5), (⟨1, by decide⟩,1)]⟩,
  ⟨(7/5), [(⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨7, by decide⟩,1), (⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨6, by decide⟩,1), (⟨11, by decide⟩,2), (⟨20, by decide⟩,5), (⟨5, by decide⟩,1), (⟨14, by decide⟩,3), (⟨17, by decide⟩,4), (⟨10, by decide⟩,2), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨9, by decide⟩,2), (⟨13, by decide⟩,3), (⟨19, by decide⟩,5), (⟨1, by decide⟩,1), (⟨16, by decide⟩,4)]⟩,
  ⟨(99/70), [(⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨7, by decide⟩,1), (⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨6, by decide⟩,1), (⟨11, by decide⟩,2), (⟨20, by decide⟩,5), (⟨5, by decide⟩,1), (⟨14, by decide⟩,3), (⟨17, by decide⟩,4), (⟨10, by decide⟩,2), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨9, by decide⟩,2), (⟨19, by decide⟩,5), (⟨13, by decide⟩,3), (⟨1, by decide⟩,1), (⟨16, by decide⟩,4)]⟩,
  ⟨(249/170), [(⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨7, by decide⟩,1), (⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨6, by decide⟩,1), (⟨11, by decide⟩,2), (⟨20, by decide⟩,5), (⟨5, by decide⟩,1), (⟨14, by decide⟩,3), (⟨17, by decide⟩,4), (⟨10, by decide⟩,2), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨9, by decide⟩,2), (⟨2, by decide⟩,1), (⟨19, by decide⟩,5), (⟨13, by decide⟩,3), (⟨1, by decide⟩,1), (⟨16, by decide⟩,4)]⟩,
  ⟨(3/2), [(⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨7, by decide⟩,1), (⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨6, by decide⟩,1), (⟨11, by decide⟩,2), (⟨20, by decide⟩,5), (⟨5, by decide⟩,1), (⟨14, by decide⟩,3), (⟨17, by decide⟩,4), (⟨10, by decide⟩,2), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨9, by decide⟩,2), (⟨19, by decide⟩,5), (⟨2, by decide⟩,1), (⟨13, by decide⟩,3), (⟨1, by decide⟩,1), (⟨16, by decide⟩,4)]⟩,
  ⟨(57/35), [(⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨18, by decide⟩,4), (⟨7, by decide⟩,1), (⟨15, by decide⟩,3), (⟨11, by decide⟩,2), (⟨6, by decide⟩,1), (⟨20, by decide⟩,5), (⟨5, by decide⟩,1), (⟨14, by decide⟩,3), (⟨17, by decide⟩,4), (⟨10, by decide⟩,2), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨19, by decide⟩,5), (⟨9, by decide⟩,2), (⟨13, by decide⟩,3), (⟨2, by decide⟩,1), (⟨16, by decide⟩,4), (⟨1, by decide⟩,1)]⟩,
  ⟨(49/30), [(⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨18, by decide⟩,4), (⟨7, by decide⟩,1), (⟨15, by decide⟩,3), (⟨11, by decide⟩,2), (⟨20, by decide⟩,5), (⟨6, by decide⟩,1), (⟨5, by decide⟩,1), (⟨14, by decide⟩,3), (⟨17, by decide⟩,4), (⟨10, by decide⟩,2), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨19, by decide⟩,5), (⟨9, by decide⟩,2), (⟨13, by decide⟩,3), (⟨2, by decide⟩,1), (⟨16, by decide⟩,4), (⟨1, by decide⟩,1)]⟩,
  ⟨(33/20), [(⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨18, by decide⟩,4), (⟨7, by decide⟩,1), (⟨15, by decide⟩,3), (⟨11, by decide⟩,2), (⟨20, by decide⟩,5), (⟨6, by decide⟩,1), (⟨14, by decide⟩,3), (⟨5, by decide⟩,1), (⟨17, by decide⟩,4), (⟨10, by decide⟩,2), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨19, by decide⟩,5), (⟨9, by decide⟩,2), (⟨13, by decide⟩,3), (⟨2, by decide⟩,1), (⟨16, by decide⟩,4), (⟨1, by decide⟩,1)]⟩,
  ⟨(117/70), [(⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨7, by decide⟩,1), (⟨11, by decide⟩,2), (⟨20, by decide⟩,5), (⟨6, by decide⟩,1), (⟨14, by decide⟩,3), (⟨17, by decide⟩,4), (⟨5, by decide⟩,1), (⟨10, by decide⟩,2), (⟨4, by decide⟩,1), (⟨19, by decide⟩,5), (⟨3, by decide⟩,1), (⟨13, by decide⟩,3), (⟨9, by decide⟩,2), (⟨2, by decide⟩,1), (⟨16, by decide⟩,4), (⟨1, by decide⟩,1)]⟩,
  ⟨(17/10), [(⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨7, by decide⟩,1), (⟨11, by decide⟩,2), (⟨20, by decide⟩,5), (⟨6, by decide⟩,1), (⟨14, by decide⟩,3), (⟨17, by decide⟩,4), (⟨5, by decide⟩,1), (⟨10, by decide⟩,2), (⟨4, by decide⟩,1), (⟨19, by decide⟩,5), (⟨3, by decide⟩,1), (⟨13, by decide⟩,3), (⟨9, by decide⟩,2), (⟨16, by decide⟩,4), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1)]⟩
]
private theorem ramseyCells21Part4_checked :
    ramseyCellCheck 33 (3/10) (45/7) (17/10) (⟨0, by decide⟩ : Fin 21) (4/3)
      ramseyCells21Part4 = true := by decide +kernel

private def ramseyCells21Part5 : List (RamseyCell 21) := [
  ⟨(69/40), [(⟨8, by decide⟩,1), (⟨12, by decide⟩,2), (⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨7, by decide⟩,1), (⟨20, by decide⟩,5), (⟨11, by decide⟩,2), (⟨6, by decide⟩,1), (⟨17, by decide⟩,4), (⟨14, by decide⟩,3), (⟨5, by decide⟩,1), (⟨10, by decide⟩,2), (⟨4, by decide⟩,1), (⟨19, by decide⟩,5), (⟨3, by decide⟩,1), (⟨13, by decide⟩,3), (⟨9, by decide⟩,2), (⟨16, by decide⟩,4), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1)]⟩,
  ⟨(9/5), [(⟨12, by decide⟩,2), (⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨7, by decide⟩,1), (⟨20, by decide⟩,5), (⟨11, by decide⟩,2), (⟨6, by decide⟩,1), (⟨17, by decide⟩,4), (⟨14, by decide⟩,3), (⟨5, by decide⟩,1), (⟨10, by decide⟩,2), (⟨4, by decide⟩,1), (⟨19, by decide⟩,5), (⟨3, by decide⟩,1), (⟨13, by decide⟩,3), (⟨9, by decide⟩,2), (⟨16, by decide⟩,4), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨8, by decide⟩,2)]⟩,
  ⟨(19/10), [(⟨12, by decide⟩,2), (⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨7, by decide⟩,1), (⟨20, by decide⟩,5), (⟨11, by decide⟩,2), (⟨6, by decide⟩,1), (⟨17, by decide⟩,4), (⟨14, by decide⟩,3), (⟨5, by decide⟩,1), (⟨10, by decide⟩,2), (⟨4, by decide⟩,1), (⟨19, by decide⟩,5), (⟨13, by decide⟩,3), (⟨3, by decide⟩,1), (⟨9, by decide⟩,2), (⟨16, by decide⟩,4), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨8, by decide⟩,2)]⟩,
  ⟨(249/130), [(⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨7, by decide⟩,1), (⟨20, by decide⟩,5), (⟨11, by decide⟩,2), (⟨6, by decide⟩,1), (⟨17, by decide⟩,4), (⟨14, by decide⟩,3), (⟨5, by decide⟩,1), (⟨10, by decide⟩,2), (⟨19, by decide⟩,5), (⟨4, by decide⟩,1), (⟨13, by decide⟩,3), (⟨9, by decide⟩,2), (⟨3, by decide⟩,1), (⟨16, by decide⟩,4), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨8, by decide⟩,2), (⟨12, by decide⟩,3)]⟩,
  ⟨(27/14), [(⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨7, by decide⟩,1), (⟨20, by decide⟩,5), (⟨11, by decide⟩,2), (⟨6, by decide⟩,1), (⟨17, by decide⟩,4), (⟨14, by decide⟩,3), (⟨5, by decide⟩,1), (⟨10, by decide⟩,2), (⟨19, by decide⟩,5), (⟨4, by decide⟩,1), (⟨13, by decide⟩,3), (⟨9, by decide⟩,2), (⟨16, by decide⟩,4), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨8, by decide⟩,2), (⟨12, by decide⟩,3)]⟩,
  ⟨(29/15), [(⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨7, by decide⟩,1), (⟨20, by decide⟩,5), (⟨11, by decide⟩,2), (⟨6, by decide⟩,1), (⟨17, by decide⟩,4), (⟨14, by decide⟩,3), (⟨5, by decide⟩,1), (⟨10, by decide⟩,2), (⟨19, by decide⟩,5), (⟨4, by decide⟩,1), (⟨13, by decide⟩,3), (⟨16, by decide⟩,4), (⟨9, by decide⟩,2), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨8, by decide⟩,2), (⟨12, by decide⟩,3)]⟩,
  ⟨2, [(⟨15, by decide⟩,3), (⟨7, by decide⟩,1), (⟨20, by decide⟩,5), (⟨11, by decide⟩,2), (⟨6, by decide⟩,1), (⟨17, by decide⟩,4), (⟨14, by decide⟩,3), (⟨5, by decide⟩,1), (⟨10, by decide⟩,2), (⟨19, by decide⟩,5), (⟨4, by decide⟩,1), (⟨13, by decide⟩,3), (⟨16, by decide⟩,4), (⟨9, by decide⟩,2), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨8, by decide⟩,2), (⟨12, by decide⟩,3), (⟨18, by decide⟩,5)]⟩,
  ⟨(141/70), [(⟨15, by decide⟩,3), (⟨7, by decide⟩,1), (⟨20, by decide⟩,5), (⟨11, by decide⟩,2), (⟨6, by decide⟩,1), (⟨17, by decide⟩,4), (⟨14, by decide⟩,3), (⟨5, by decide⟩,1), (⟨10, by decide⟩,2), (⟨19, by decide⟩,5), (⟨4, by decide⟩,1), (⟨13, by decide⟩,3), (⟨16, by decide⟩,4), (⟨9, by decide⟩,2), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨8, by decide⟩,2), (⟨18, by decide⟩,5), (⟨12, by decide⟩,3)]⟩,
  ⟨(267/130), [(⟨15, by decide⟩,3), (⟨7, by decide⟩,1), (⟨20, by decide⟩,5), (⟨11, by decide⟩,2), (⟨6, by decide⟩,1), (⟨17, by decide⟩,4), (⟨14, by decide⟩,3), (⟨5, by decide⟩,1), (⟨10, by decide⟩,2), (⟨19, by decide⟩,5), (⟨4, by decide⟩,1), (⟨13, by decide⟩,3), (⟨16, by decide⟩,4), (⟨9, by decide⟩,2), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨8, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,5), (⟨12, by decide⟩,3)]⟩,
  ⟨(351/170), [(⟨15, by decide⟩,3), (⟨20, by decide⟩,5), (⟨7, by decide⟩,1), (⟨11, by decide⟩,2), (⟨6, by decide⟩,1), (⟨17, by decide⟩,4), (⟨14, by decide⟩,3), (⟨5, by decide⟩,1), (⟨10, by decide⟩,2), (⟨19, by decide⟩,5), (⟨4, by decide⟩,1), (⟨13, by decide⟩,3), (⟨16, by decide⟩,4), (⟨9, by decide⟩,2), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨8, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,5), (⟨12, by decide⟩,3)]⟩
]
private theorem ramseyCells21Part5_checked :
    ramseyCellCheck 33 (3/10) (45/7) (351/170) (⟨0, by decide⟩ : Fin 21) (17/10)
      ramseyCells21Part5 = true := by decide +kernel

private def ramseyCells21Part6 : List (RamseyCell 21) := [
  ⟨(21/10), [(⟨15, by decide⟩,3), (⟨20, by decide⟩,5), (⟨7, by decide⟩,1), (⟨11, by decide⟩,2), (⟨6, by decide⟩,1), (⟨17, by decide⟩,4), (⟨14, by decide⟩,3), (⟨5, by decide⟩,1), (⟨10, by decide⟩,2), (⟨19, by decide⟩,5), (⟨4, by decide⟩,1), (⟨13, by decide⟩,3), (⟨16, by decide⟩,4), (⟨9, by decide⟩,2), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨8, by decide⟩,2), (⟨18, by decide⟩,5), (⟨1, by decide⟩,1), (⟨12, by decide⟩,3)]⟩,
  ⟨(78/35), [(⟨20, by decide⟩,5), (⟨7, by decide⟩,1), (⟨11, by decide⟩,2), (⟨17, by decide⟩,4), (⟨6, by decide⟩,1), (⟨14, by decide⟩,3), (⟨10, by decide⟩,2), (⟨5, by decide⟩,1), (⟨19, by decide⟩,5), (⟨4, by decide⟩,1), (⟨13, by decide⟩,3), (⟨16, by decide⟩,4), (⟨9, by decide⟩,2), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨18, by decide⟩,5), (⟨8, by decide⟩,2), (⟨12, by decide⟩,3), (⟨1, by decide⟩,1), (⟨15, by decide⟩,4)]⟩,
  ⟨(67/30), [(⟨20, by decide⟩,5), (⟨7, by decide⟩,1), (⟨11, by decide⟩,2), (⟨17, by decide⟩,4), (⟨6, by decide⟩,1), (⟨14, by decide⟩,3), (⟨10, by decide⟩,2), (⟨19, by decide⟩,5), (⟨5, by decide⟩,1), (⟨4, by decide⟩,1), (⟨13, by decide⟩,3), (⟨16, by decide⟩,4), (⟨9, by decide⟩,2), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨18, by decide⟩,5), (⟨8, by decide⟩,2), (⟨12, by decide⟩,3), (⟨1, by decide⟩,1), (⟨15, by decide⟩,4)]⟩,
  ⟨(9/4), [(⟨20, by decide⟩,5), (⟨7, by decide⟩,1), (⟨11, by decide⟩,2), (⟨17, by decide⟩,4), (⟨6, by decide⟩,1), (⟨14, by decide⟩,3), (⟨10, by decide⟩,2), (⟨19, by decide⟩,5), (⟨5, by decide⟩,1), (⟨13, by decide⟩,3), (⟨4, by decide⟩,1), (⟨16, by decide⟩,4), (⟨9, by decide⟩,2), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨18, by decide⟩,5), (⟨8, by decide⟩,2), (⟨12, by decide⟩,3), (⟨1, by decide⟩,1), (⟨15, by decide⟩,4)]⟩,
  ⟨(159/70), [(⟨7, by decide⟩,1), (⟨11, by decide⟩,2), (⟨17, by decide⟩,4), (⟨14, by decide⟩,3), (⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨19, by decide⟩,5), (⟨5, by decide⟩,1), (⟨13, by decide⟩,3), (⟨16, by decide⟩,4), (⟨4, by decide⟩,1), (⟨9, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,5), (⟨2, by decide⟩,1), (⟨12, by decide⟩,3), (⟨8, by decide⟩,2), (⟨1, by decide⟩,1), (⟨15, by decide⟩,4), (⟨20, by decide⟩,6)]⟩,
  ⟨(23/10), [(⟨7, by decide⟩,1), (⟨11, by decide⟩,2), (⟨17, by decide⟩,4), (⟨14, by decide⟩,3), (⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨19, by decide⟩,5), (⟨5, by decide⟩,1), (⟨13, by decide⟩,3), (⟨16, by decide⟩,4), (⟨4, by decide⟩,1), (⟨9, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,5), (⟨2, by decide⟩,1), (⟨12, by decide⟩,3), (⟨8, by decide⟩,2), (⟨15, by decide⟩,4), (⟨1, by decide⟩,1), (⟨20, by decide⟩,6)]⟩,
  ⟨(453/190), [(⟨7, by decide⟩,1), (⟨11, by decide⟩,2), (⟨17, by decide⟩,4), (⟨14, by decide⟩,3), (⟨6, by decide⟩,1), (⟨19, by decide⟩,5), (⟨10, by decide⟩,2), (⟨5, by decide⟩,1), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨4, by decide⟩,1), (⟨9, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,5), (⟨2, by decide⟩,1), (⟨12, by decide⟩,3), (⟨8, by decide⟩,2), (⟨15, by decide⟩,4), (⟨1, by decide⟩,1), (⟨20, by decide⟩,6)]⟩,
  ⟨(12/5), [(⟨7, by decide⟩,1), (⟨11, by decide⟩,2), (⟨17, by decide⟩,4), (⟨14, by decide⟩,3), (⟨6, by decide⟩,1), (⟨19, by decide⟩,5), (⟨10, by decide⟩,2), (⟨5, by decide⟩,1), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨4, by decide⟩,1), (⟨9, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,5), (⟨2, by decide⟩,1), (⟨12, by decide⟩,3), (⟨8, by decide⟩,2), (⟨15, by decide⟩,4), (⟨20, by decide⟩,6), (⟨1, by decide⟩,1)]⟩,
  ⟨(5/2), [(⟨7, by decide⟩,1), (⟨11, by decide⟩,2), (⟨17, by decide⟩,4), (⟨14, by decide⟩,3), (⟨6, by decide⟩,1), (⟨19, by decide⟩,5), (⟨10, by decide⟩,2), (⟨5, by decide⟩,1), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨4, by decide⟩,1), (⟨9, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,5), (⟨12, by decide⟩,3), (⟨2, by decide⟩,1), (⟨8, by decide⟩,2), (⟨15, by decide⟩,4), (⟨20, by decide⟩,6), (⟨1, by decide⟩,1)]⟩,
  ⟨(327/130), [(⟨7, by decide⟩,1), (⟨11, by decide⟩,2), (⟨17, by decide⟩,4), (⟨14, by decide⟩,3), (⟨6, by decide⟩,1), (⟨19, by decide⟩,5), (⟨10, by decide⟩,2), (⟨5, by decide⟩,1), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨4, by decide⟩,1), (⟨9, by decide⟩,2), (⟨18, by decide⟩,5), (⟨3, by decide⟩,1), (⟨12, by decide⟩,3), (⟨8, by decide⟩,2), (⟨2, by decide⟩,1), (⟨15, by decide⟩,4), (⟨20, by decide⟩,6), (⟨1, by decide⟩,1)]⟩
]
private theorem ramseyCells21Part6_checked :
    ramseyCellCheck 33 (3/10) (45/7) (327/130) (⟨0, by decide⟩ : Fin 21) (351/170)
      ramseyCells21Part6 = true := by decide +kernel

private def ramseyCells21Part7 : List (RamseyCell 21) := [
  ⟨(177/70), [(⟨7, by decide⟩,1), (⟨11, by decide⟩,2), (⟨17, by decide⟩,4), (⟨14, by decide⟩,3), (⟨6, by decide⟩,1), (⟨19, by decide⟩,5), (⟨10, by decide⟩,2), (⟨5, by decide⟩,1), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨4, by decide⟩,1), (⟨9, by decide⟩,2), (⟨18, by decide⟩,5), (⟨3, by decide⟩,1), (⟨12, by decide⟩,3), (⟨8, by decide⟩,2), (⟨15, by decide⟩,4), (⟨2, by decide⟩,1), (⟨20, by decide⟩,6), (⟨1, by decide⟩,1)]⟩,
  ⟨(77/30), [(⟨7, by decide⟩,1), (⟨11, by decide⟩,2), (⟨17, by decide⟩,4), (⟨14, by decide⟩,3), (⟨6, by decide⟩,1), (⟨19, by decide⟩,5), (⟨10, by decide⟩,2), (⟨5, by decide⟩,1), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨4, by decide⟩,1), (⟨9, by decide⟩,2), (⟨18, by decide⟩,5), (⟨3, by decide⟩,1), (⟨12, by decide⟩,3), (⟨15, by decide⟩,4), (⟨8, by decide⟩,2), (⟨2, by decide⟩,1), (⟨20, by decide⟩,6), (⟨1, by decide⟩,1)]⟩,
  ⟨(13/5), [(⟨7, by decide⟩,1), (⟨11, by decide⟩,2), (⟨17, by decide⟩,4), (⟨14, by decide⟩,3), (⟨6, by decide⟩,1), (⟨19, by decide⟩,5), (⟨10, by decide⟩,2), (⟨5, by decide⟩,1), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨4, by decide⟩,1), (⟨9, by decide⟩,2), (⟨18, by decide⟩,5), (⟨3, by decide⟩,1), (⟨12, by decide⟩,3), (⟨15, by decide⟩,4), (⟨8, by decide⟩,2), (⟨20, by decide⟩,6), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1)]⟩,
  ⟨(183/70), [(⟨7, by decide⟩,1), (⟨17, by decide⟩,4), (⟨11, by decide⟩,2), (⟨14, by decide⟩,3), (⟨6, by decide⟩,1), (⟨19, by decide⟩,5), (⟨10, by decide⟩,2), (⟨5, by decide⟩,1), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨4, by decide⟩,1), (⟨9, by decide⟩,2), (⟨18, by decide⟩,5), (⟨3, by decide⟩,1), (⟨12, by decide⟩,3), (⟨15, by decide⟩,4), (⟨20, by decide⟩,6), (⟨8, by decide⟩,2), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1)]⟩,
  ⟨(69/26), [(⟨17, by decide⟩,4), (⟨11, by decide⟩,2), (⟨14, by decide⟩,3), (⟨6, by decide⟩,1), (⟨19, by decide⟩,5), (⟨10, by decide⟩,2), (⟨5, by decide⟩,1), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨4, by decide⟩,1), (⟨9, by decide⟩,2), (⟨18, by decide⟩,5), (⟨3, by decide⟩,1), (⟨12, by decide⟩,3), (⟨15, by decide⟩,4), (⟨20, by decide⟩,6), (⟨8, by decide⟩,2), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨7, by decide⟩,2)]⟩,
  ⟨(453/170), [(⟨17, by decide⟩,4), (⟨11, by decide⟩,2), (⟨14, by decide⟩,3), (⟨19, by decide⟩,5), (⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨5, by decide⟩,1), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨4, by decide⟩,1), (⟨9, by decide⟩,2), (⟨18, by decide⟩,5), (⟨3, by decide⟩,1), (⟨12, by decide⟩,3), (⟨15, by decide⟩,4), (⟨20, by decide⟩,6), (⟨8, by decide⟩,2), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨7, by decide⟩,2)]⟩,
  ⟨(27/10), [(⟨11, by decide⟩,2), (⟨14, by decide⟩,3), (⟨19, by decide⟩,5), (⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨5, by decide⟩,1), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨4, by decide⟩,1), (⟨9, by decide⟩,2), (⟨18, by decide⟩,5), (⟨3, by decide⟩,1), (⟨12, by decide⟩,3), (⟨15, by decide⟩,4), (⟨20, by decide⟩,6), (⟨8, by decide⟩,2), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨7, by decide⟩,2), (⟨17, by decide⟩,5)]⟩,
  ⟨(111/40), [(⟨14, by decide⟩,3), (⟨19, by decide⟩,5), (⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨16, by decide⟩,4), (⟨5, by decide⟩,1), (⟨13, by decide⟩,3), (⟨9, by decide⟩,2), (⟨4, by decide⟩,1), (⟨18, by decide⟩,5), (⟨3, by decide⟩,1), (⟨12, by decide⟩,3), (⟨20, by decide⟩,6), (⟨15, by decide⟩,4), (⟨8, by decide⟩,2), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨17, by decide⟩,5), (⟨7, by decide⟩,2), (⟨11, by decide⟩,3)]⟩,
  ⟨(477/170), [(⟨14, by decide⟩,3), (⟨19, by decide⟩,5), (⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨16, by decide⟩,4), (⟨5, by decide⟩,1), (⟨13, by decide⟩,3), (⟨9, by decide⟩,2), (⟨4, by decide⟩,1), (⟨18, by decide⟩,5), (⟨3, by decide⟩,1), (⟨20, by decide⟩,6), (⟨12, by decide⟩,3), (⟨15, by decide⟩,4), (⟨8, by decide⟩,2), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨17, by decide⟩,5), (⟨7, by decide⟩,2), (⟨11, by decide⟩,3)]⟩,
  ⟨(99/35), [(⟨14, by decide⟩,3), (⟨19, by decide⟩,5), (⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨16, by decide⟩,4), (⟨5, by decide⟩,1), (⟨13, by decide⟩,3), (⟨9, by decide⟩,2), (⟨4, by decide⟩,1), (⟨18, by decide⟩,5), (⟨20, by decide⟩,6), (⟨3, by decide⟩,1), (⟨12, by decide⟩,3), (⟨15, by decide⟩,4), (⟨8, by decide⟩,2), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨17, by decide⟩,5), (⟨7, by decide⟩,2), (⟨11, by decide⟩,3)]⟩
]
private theorem ramseyCells21Part7_checked :
    ramseyCellCheck 33 (3/10) (45/7) (99/35) (⟨0, by decide⟩ : Fin 21) (327/130)
      ramseyCells21Part7 = true := by decide +kernel

private def ramseyCells21Part8 : List (RamseyCell 21) := [
  ⟨(17/6), [(⟨14, by decide⟩,3), (⟨19, by decide⟩,5), (⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨16, by decide⟩,4), (⟨5, by decide⟩,1), (⟨13, by decide⟩,3), (⟨9, by decide⟩,2), (⟨18, by decide⟩,5), (⟨4, by decide⟩,1), (⟨20, by decide⟩,6), (⟨3, by decide⟩,1), (⟨12, by decide⟩,3), (⟨15, by decide⟩,4), (⟨8, by decide⟩,2), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨17, by decide⟩,5), (⟨7, by decide⟩,2), (⟨11, by decide⟩,3)]⟩,
  ⟨(57/20), [(⟨14, by decide⟩,3), (⟨19, by decide⟩,5), (⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨16, by decide⟩,4), (⟨5, by decide⟩,1), (⟨13, by decide⟩,3), (⟨9, by decide⟩,2), (⟨18, by decide⟩,5), (⟨4, by decide⟩,1), (⟨20, by decide⟩,6), (⟨12, by decide⟩,3), (⟨3, by decide⟩,1), (⟨15, by decide⟩,4), (⟨8, by decide⟩,2), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨17, by decide⟩,5), (⟨7, by decide⟩,2), (⟨11, by decide⟩,3)]⟩,
  ⟨(201/70), [(⟨14, by decide⟩,3), (⟨19, by decide⟩,5), (⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨5, by decide⟩,1), (⟨9, by decide⟩,2), (⟨18, by decide⟩,5), (⟨4, by decide⟩,1), (⟨20, by decide⟩,6), (⟨12, by decide⟩,3), (⟨15, by decide⟩,4), (⟨3, by decide⟩,1), (⟨8, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,5), (⟨1, by decide⟩,1), (⟨11, by decide⟩,3), (⟨7, by decide⟩,2)]⟩,
  ⟨(29/10), [(⟨19, by decide⟩,5), (⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨5, by decide⟩,1), (⟨9, by decide⟩,2), (⟨18, by decide⟩,5), (⟨4, by decide⟩,1), (⟨20, by decide⟩,6), (⟨12, by decide⟩,3), (⟨15, by decide⟩,4), (⟨3, by decide⟩,1), (⟨8, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,5), (⟨1, by decide⟩,1), (⟨11, by decide⟩,3), (⟨7, by decide⟩,2), (⟨14, by decide⟩,4)]⟩,
  ⟨(567/190), [(⟨19, by decide⟩,5), (⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨5, by decide⟩,1), (⟨18, by decide⟩,5), (⟨9, by decide⟩,2), (⟨4, by decide⟩,1), (⟨20, by decide⟩,6), (⟨15, by decide⟩,4), (⟨12, by decide⟩,3), (⟨3, by decide⟩,1), (⟨8, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,5), (⟨1, by decide⟩,1), (⟨11, by decide⟩,3), (⟨7, by decide⟩,2), (⟨14, by decide⟩,4)]⟩,
  ⟨3, [(⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨5, by decide⟩,1), (⟨18, by decide⟩,5), (⟨9, by decide⟩,2), (⟨4, by decide⟩,1), (⟨20, by decide⟩,6), (⟨15, by decide⟩,4), (⟨12, by decide⟩,3), (⟨3, by decide⟩,1), (⟨8, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,5), (⟨1, by decide⟩,1), (⟨11, by decide⟩,3), (⟨7, by decide⟩,2), (⟨14, by decide⟩,4), (⟨19, by decide⟩,6)]⟩,
  ⟨(31/10), [(⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨5, by decide⟩,1), (⟨18, by decide⟩,5), (⟨9, by decide⟩,2), (⟨4, by decide⟩,1), (⟨20, by decide⟩,6), (⟨15, by decide⟩,4), (⟨12, by decide⟩,3), (⟨3, by decide⟩,1), (⟨8, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,5), (⟨11, by decide⟩,3), (⟨1, by decide⟩,1), (⟨7, by decide⟩,2), (⟨14, by decide⟩,4), (⟨19, by decide⟩,6)]⟩,
  ⟨(249/80), [(⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨5, by decide⟩,1), (⟨18, by decide⟩,5), (⟨9, by decide⟩,2), (⟨4, by decide⟩,1), (⟨20, by decide⟩,6), (⟨15, by decide⟩,4), (⟨12, by decide⟩,3), (⟨3, by decide⟩,1), (⟨8, by decide⟩,2), (⟨17, by decide⟩,5), (⟨2, by decide⟩,1), (⟨11, by decide⟩,3), (⟨7, by decide⟩,2), (⟨1, by decide⟩,1), (⟨14, by decide⟩,4), (⟨19, by decide⟩,6)]⟩,
  ⟨(81/26), [(⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨5, by decide⟩,1), (⟨18, by decide⟩,5), (⟨9, by decide⟩,2), (⟨20, by decide⟩,6), (⟨4, by decide⟩,1), (⟨15, by decide⟩,4), (⟨12, by decide⟩,3), (⟨3, by decide⟩,1), (⟨8, by decide⟩,2), (⟨17, by decide⟩,5), (⟨2, by decide⟩,1), (⟨11, by decide⟩,3), (⟨7, by decide⟩,2), (⟨1, by decide⟩,1), (⟨14, by decide⟩,4), (⟨19, by decide⟩,6)]⟩,
  ⟨(219/70), [(⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨5, by decide⟩,1), (⟨18, by decide⟩,5), (⟨9, by decide⟩,2), (⟨20, by decide⟩,6), (⟨4, by decide⟩,1), (⟨15, by decide⟩,4), (⟨12, by decide⟩,3), (⟨3, by decide⟩,1), (⟨8, by decide⟩,2), (⟨17, by decide⟩,5), (⟨2, by decide⟩,1), (⟨11, by decide⟩,3), (⟨7, by decide⟩,2), (⟨14, by decide⟩,4), (⟨1, by decide⟩,1), (⟨19, by decide⟩,6)]⟩
]
private theorem ramseyCells21Part8_checked :
    ramseyCellCheck 33 (3/10) (45/7) (219/70) (⟨0, by decide⟩ : Fin 21) (99/35)
      ramseyCells21Part8 = true := by decide +kernel

private def ramseyCells21Part9 : List (RamseyCell 21) := [
  ⟨(19/6), [(⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨5, by decide⟩,1), (⟨18, by decide⟩,5), (⟨9, by decide⟩,2), (⟨20, by decide⟩,6), (⟨4, by decide⟩,1), (⟨15, by decide⟩,4), (⟨12, by decide⟩,3), (⟨3, by decide⟩,1), (⟨8, by decide⟩,2), (⟨17, by decide⟩,5), (⟨2, by decide⟩,1), (⟨11, by decide⟩,3), (⟨14, by decide⟩,4), (⟨7, by decide⟩,2), (⟨1, by decide⟩,1), (⟨19, by decide⟩,6)]⟩,
  ⟨(16/5), [(⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨16, by decide⟩,4), (⟨13, by decide⟩,3), (⟨5, by decide⟩,1), (⟨18, by decide⟩,5), (⟨9, by decide⟩,2), (⟨20, by decide⟩,6), (⟨4, by decide⟩,1), (⟨15, by decide⟩,4), (⟨12, by decide⟩,3), (⟨3, by decide⟩,1), (⟨8, by decide⟩,2), (⟨17, by decide⟩,5), (⟨2, by decide⟩,1), (⟨11, by decide⟩,3), (⟨14, by decide⟩,4), (⟨7, by decide⟩,2), (⟨19, by decide⟩,6), (⟨1, by decide⟩,1)]⟩,
  ⟨(423/130), [(⟨6, by decide⟩,1), (⟨16, by decide⟩,4), (⟨10, by decide⟩,2), (⟨13, by decide⟩,3), (⟨5, by decide⟩,1), (⟨18, by decide⟩,5), (⟨9, by decide⟩,2), (⟨20, by decide⟩,6), (⟨4, by decide⟩,1), (⟨15, by decide⟩,4), (⟨12, by decide⟩,3), (⟨3, by decide⟩,1), (⟨8, by decide⟩,2), (⟨17, by decide⟩,5), (⟨2, by decide⟩,1), (⟨11, by decide⟩,3), (⟨14, by decide⟩,4), (⟨19, by decide⟩,6), (⟨7, by decide⟩,2), (⟨1, by decide⟩,1)]⟩,
  ⟨(33/10), [(⟨6, by decide⟩,1), (⟨16, by decide⟩,4), (⟨10, by decide⟩,2), (⟨13, by decide⟩,3), (⟨18, by decide⟩,5), (⟨5, by decide⟩,1), (⟨9, by decide⟩,2), (⟨20, by decide⟩,6), (⟨4, by decide⟩,1), (⟨15, by decide⟩,4), (⟨12, by decide⟩,3), (⟨3, by decide⟩,1), (⟨8, by decide⟩,2), (⟨17, by decide⟩,5), (⟨2, by decide⟩,1), (⟨11, by decide⟩,3), (⟨14, by decide⟩,4), (⟨19, by decide⟩,6), (⟨7, by decide⟩,2), (⟨1, by decide⟩,1)]⟩,
  ⟨(27/8), [(⟨16, by decide⟩,4), (⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨13, by decide⟩,3), (⟨18, by decide⟩,5), (⟨5, by decide⟩,1), (⟨20, by decide⟩,6), (⟨9, by decide⟩,2), (⟨15, by decide⟩,4), (⟨4, by decide⟩,1), (⟨12, by decide⟩,3), (⟨8, by decide⟩,2), (⟨3, by decide⟩,1), (⟨17, by decide⟩,5), (⟨2, by decide⟩,1), (⟨11, by decide⟩,3), (⟨19, by decide⟩,6), (⟨14, by decide⟩,4), (⟨7, by decide⟩,2), (⟨1, by decide⟩,1)]⟩,
  ⟨(579/170), [(⟨16, by decide⟩,4), (⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨13, by decide⟩,3), (⟨18, by decide⟩,5), (⟨5, by decide⟩,1), (⟨20, by decide⟩,6), (⟨9, by decide⟩,2), (⟨15, by decide⟩,4), (⟨4, by decide⟩,1), (⟨12, by decide⟩,3), (⟨8, by decide⟩,2), (⟨3, by decide⟩,1), (⟨17, by decide⟩,5), (⟨2, by decide⟩,1), (⟨19, by decide⟩,6), (⟨11, by decide⟩,3), (⟨14, by decide⟩,4), (⟨7, by decide⟩,2), (⟨1, by decide⟩,1)]⟩,
  ⟨(24/7), [(⟨16, by decide⟩,4), (⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨13, by decide⟩,3), (⟨18, by decide⟩,5), (⟨5, by decide⟩,1), (⟨20, by decide⟩,6), (⟨9, by decide⟩,2), (⟨15, by decide⟩,4), (⟨4, by decide⟩,1), (⟨12, by decide⟩,3), (⟨8, by decide⟩,2), (⟨3, by decide⟩,1), (⟨17, by decide⟩,5), (⟨19, by decide⟩,6), (⟨2, by decide⟩,1), (⟨11, by decide⟩,3), (⟨14, by decide⟩,4), (⟨7, by decide⟩,2), (⟨1, by decide⟩,1)]⟩,
  ⟨(103/30), [(⟨16, by decide⟩,4), (⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨13, by decide⟩,3), (⟨18, by decide⟩,5), (⟨5, by decide⟩,1), (⟨20, by decide⟩,6), (⟨9, by decide⟩,2), (⟨15, by decide⟩,4), (⟨4, by decide⟩,1), (⟨12, by decide⟩,3), (⟨8, by decide⟩,2), (⟨17, by decide⟩,5), (⟨3, by decide⟩,1), (⟨19, by decide⟩,6), (⟨2, by decide⟩,1), (⟨11, by decide⟩,3), (⟨14, by decide⟩,4), (⟨7, by decide⟩,2), (⟨1, by decide⟩,1)]⟩,
  ⟨(69/20), [(⟨16, by decide⟩,4), (⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨13, by decide⟩,3), (⟨18, by decide⟩,5), (⟨5, by decide⟩,1), (⟨20, by decide⟩,6), (⟨9, by decide⟩,2), (⟨15, by decide⟩,4), (⟨4, by decide⟩,1), (⟨12, by decide⟩,3), (⟨8, by decide⟩,2), (⟨17, by decide⟩,5), (⟨3, by decide⟩,1), (⟨19, by decide⟩,6), (⟨11, by decide⟩,3), (⟨2, by decide⟩,1), (⟨14, by decide⟩,4), (⟨7, by decide⟩,2), (⟨1, by decide⟩,1)]⟩,
  ⟨(7/2), [(⟨10, by decide⟩,2), (⟨6, by decide⟩,1), (⟨13, by decide⟩,3), (⟨18, by decide⟩,5), (⟨5, by decide⟩,1), (⟨20, by decide⟩,6), (⟨9, by decide⟩,2), (⟨15, by decide⟩,4), (⟨12, by decide⟩,3), (⟨4, by decide⟩,1), (⟨8, by decide⟩,2), (⟨17, by decide⟩,5), (⟨3, by decide⟩,1), (⟨19, by decide⟩,6), (⟨11, by decide⟩,3), (⟨14, by decide⟩,4), (⟨2, by decide⟩,1), (⟨7, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,5)]⟩
]
private theorem ramseyCells21Part9_checked :
    ramseyCellCheck 33 (3/10) (45/7) (7/2) (⟨0, by decide⟩ : Fin 21) (219/70)
      ramseyCells21Part9 = true := by decide +kernel

private def ramseyCells21Part10 : List (RamseyCell 21) := [
  ⟨(18/5), [(⟨10, by decide⟩,2), (⟨6, by decide⟩,1), (⟨13, by decide⟩,3), (⟨18, by decide⟩,5), (⟨20, by decide⟩,6), (⟨5, by decide⟩,1), (⟨9, by decide⟩,2), (⟨15, by decide⟩,4), (⟨12, by decide⟩,3), (⟨4, by decide⟩,1), (⟨17, by decide⟩,5), (⟨8, by decide⟩,2), (⟨3, by decide⟩,1), (⟨19, by decide⟩,6), (⟨14, by decide⟩,4), (⟨11, by decide⟩,3), (⟨2, by decide⟩,1), (⟨7, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,5)]⟩,
  ⟨(37/10), [(⟨6, by decide⟩,1), (⟨13, by decide⟩,3), (⟨18, by decide⟩,5), (⟨20, by decide⟩,6), (⟨5, by decide⟩,1), (⟨9, by decide⟩,2), (⟨15, by decide⟩,4), (⟨12, by decide⟩,3), (⟨4, by decide⟩,1), (⟨17, by decide⟩,5), (⟨8, by decide⟩,2), (⟨3, by decide⟩,1), (⟨19, by decide⟩,6), (⟨14, by decide⟩,4), (⟨11, by decide⟩,3), (⟨2, by decide⟩,1), (⟨7, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,5), (⟨10, by decide⟩,3)]⟩,
  ⟨(297/80), [(⟨13, by decide⟩,3), (⟨18, by decide⟩,5), (⟨20, by decide⟩,6), (⟨5, by decide⟩,1), (⟨9, by decide⟩,2), (⟨15, by decide⟩,4), (⟨12, by decide⟩,3), (⟨4, by decide⟩,1), (⟨17, by decide⟩,5), (⟨8, by decide⟩,2), (⟨3, by decide⟩,1), (⟨19, by decide⟩,6), (⟨14, by decide⟩,4), (⟨11, by decide⟩,3), (⟨2, by decide⟩,1), (⟨7, by decide⟩,2), (⟨16, by decide⟩,5), (⟨1, by decide⟩,1), (⟨10, by decide⟩,3), (⟨6, by decide⟩,2)]⟩,
  ⟨(483/130), [(⟨13, by decide⟩,3), (⟨18, by decide⟩,5), (⟨20, by decide⟩,6), (⟨5, by decide⟩,1), (⟨9, by decide⟩,2), (⟨15, by decide⟩,4), (⟨12, by decide⟩,3), (⟨4, by decide⟩,1), (⟨17, by decide⟩,5), (⟨8, by decide⟩,2), (⟨19, by decide⟩,6), (⟨3, by decide⟩,1), (⟨14, by decide⟩,4), (⟨11, by decide⟩,3), (⟨2, by decide⟩,1), (⟨7, by decide⟩,2), (⟨16, by decide⟩,5), (⟨1, by decide⟩,1), (⟨10, by decide⟩,3), (⟨6, by decide⟩,2)]⟩,
  ⟨(261/70), [(⟨18, by decide⟩,5), (⟨20, by decide⟩,6), (⟨5, by decide⟩,1), (⟨9, by decide⟩,2), (⟨15, by decide⟩,4), (⟨12, by decide⟩,3), (⟨4, by decide⟩,1), (⟨17, by decide⟩,5), (⟨8, by decide⟩,2), (⟨19, by decide⟩,6), (⟨3, by decide⟩,1), (⟨14, by decide⟩,4), (⟨11, by decide⟩,3), (⟨2, by decide⟩,1), (⟨7, by decide⟩,2), (⟨16, by decide⟩,5), (⟨1, by decide⟩,1), (⟨10, by decide⟩,3), (⟨6, by decide⟩,2), (⟨13, by decide⟩,4)]⟩,
  ⟨(113/30), [(⟨18, by decide⟩,5), (⟨20, by decide⟩,6), (⟨5, by decide⟩,1), (⟨9, by decide⟩,2), (⟨15, by decide⟩,4), (⟨12, by decide⟩,3), (⟨4, by decide⟩,1), (⟨17, by decide⟩,5), (⟨8, by decide⟩,2), (⟨19, by decide⟩,6), (⟨3, by decide⟩,1), (⟨14, by decide⟩,4), (⟨11, by decide⟩,3), (⟨2, by decide⟩,1), (⟨7, by decide⟩,2), (⟨16, by decide⟩,5), (⟨1, by decide⟩,1), (⟨10, by decide⟩,3), (⟨13, by decide⟩,4), (⟨6, by decide⟩,2)]⟩,
  ⟨(19/5), [(⟨20, by decide⟩,6), (⟨5, by decide⟩,1), (⟨9, by decide⟩,2), (⟨15, by decide⟩,4), (⟨12, by decide⟩,3), (⟨4, by decide⟩,1), (⟨17, by decide⟩,5), (⟨8, by decide⟩,2), (⟨19, by decide⟩,6), (⟨3, by decide⟩,1), (⟨14, by decide⟩,4), (⟨11, by decide⟩,3), (⟨2, by decide⟩,1), (⟨7, by decide⟩,2), (⟨16, by decide⟩,5), (⟨1, by decide⟩,1), (⟨10, by decide⟩,3), (⟨13, by decide⟩,4), (⟨6, by decide⟩,2), (⟨18, by decide⟩,6)]⟩,
  ⟨(501/130), [(⟨20, by decide⟩,6), (⟨5, by decide⟩,1), (⟨15, by decide⟩,4), (⟨9, by decide⟩,2), (⟨12, by decide⟩,3), (⟨4, by decide⟩,1), (⟨17, by decide⟩,5), (⟨8, by decide⟩,2), (⟨19, by decide⟩,6), (⟨3, by decide⟩,1), (⟨14, by decide⟩,4), (⟨11, by decide⟩,3), (⟨2, by decide⟩,1), (⟨7, by decide⟩,2), (⟨16, by decide⟩,5), (⟨1, by decide⟩,1), (⟨10, by decide⟩,3), (⟨13, by decide⟩,4), (⟨18, by decide⟩,6), (⟨6, by decide⟩,2)]⟩,
  ⟨(39/10), [(⟨20, by decide⟩,6), (⟨5, by decide⟩,1), (⟨15, by decide⟩,4), (⟨9, by decide⟩,2), (⟨12, by decide⟩,3), (⟨17, by decide⟩,5), (⟨4, by decide⟩,1), (⟨8, by decide⟩,2), (⟨19, by decide⟩,6), (⟨3, by decide⟩,1), (⟨14, by decide⟩,4), (⟨11, by decide⟩,3), (⟨2, by decide⟩,1), (⟨7, by decide⟩,2), (⟨16, by decide⟩,5), (⟨1, by decide⟩,1), (⟨10, by decide⟩,3), (⟨13, by decide⟩,4), (⟨18, by decide⟩,6), (⟨6, by decide⟩,2)]⟩,
  ⟨(159/40), [(⟨15, by decide⟩,4), (⟨5, by decide⟩,1), (⟨9, by decide⟩,2), (⟨12, by decide⟩,3), (⟨17, by decide⟩,5), (⟨4, by decide⟩,1), (⟨19, by decide⟩,6), (⟨8, by decide⟩,2), (⟨14, by decide⟩,4), (⟨3, by decide⟩,1), (⟨11, by decide⟩,3), (⟨7, by decide⟩,2), (⟨2, by decide⟩,1), (⟨16, by decide⟩,5), (⟨1, by decide⟩,1), (⟨10, by decide⟩,3), (⟨18, by decide⟩,6), (⟨13, by decide⟩,4), (⟨6, by decide⟩,2), (⟨20, by decide⟩,7)]⟩
]
private theorem ramseyCells21Part10_checked :
    ramseyCellCheck 33 (3/10) (45/7) (159/40) (⟨0, by decide⟩ : Fin 21) (7/2)
      ramseyCells21Part10 = true := by decide +kernel

private def ramseyCells21Part11 : List (RamseyCell 21) := [
  ⟨(279/70), [(⟨15, by decide⟩,4), (⟨5, by decide⟩,1), (⟨9, by decide⟩,2), (⟨12, by decide⟩,3), (⟨17, by decide⟩,5), (⟨4, by decide⟩,1), (⟨19, by decide⟩,6), (⟨8, by decide⟩,2), (⟨14, by decide⟩,4), (⟨3, by decide⟩,1), (⟨11, by decide⟩,3), (⟨7, by decide⟩,2), (⟨2, by decide⟩,1), (⟨16, by decide⟩,5), (⟨1, by decide⟩,1), (⟨18, by decide⟩,6), (⟨10, by decide⟩,3), (⟨13, by decide⟩,4), (⟨6, by decide⟩,2), (⟨20, by decide⟩,7)]⟩,
  ⟨(681/170), [(⟨15, by decide⟩,4), (⟨5, by decide⟩,1), (⟨9, by decide⟩,2), (⟨12, by decide⟩,3), (⟨17, by decide⟩,5), (⟨4, by decide⟩,1), (⟨19, by decide⟩,6), (⟨8, by decide⟩,2), (⟨14, by decide⟩,4), (⟨3, by decide⟩,1), (⟨11, by decide⟩,3), (⟨7, by decide⟩,2), (⟨2, by decide⟩,1), (⟨16, by decide⟩,5), (⟨1, by decide⟩,1), (⟨18, by decide⟩,6), (⟨10, by decide⟩,3), (⟨13, by decide⟩,4), (⟨20, by decide⟩,7), (⟨6, by decide⟩,2)]⟩,
  ⟨(141/35), [(⟨15, by decide⟩,4), (⟨5, by decide⟩,1), (⟨9, by decide⟩,2), (⟨12, by decide⟩,3), (⟨17, by decide⟩,5), (⟨4, by decide⟩,1), (⟨19, by decide⟩,6), (⟨8, by decide⟩,2), (⟨14, by decide⟩,4), (⟨3, by decide⟩,1), (⟨11, by decide⟩,3), (⟨7, by decide⟩,2), (⟨2, by decide⟩,1), (⟨16, by decide⟩,5), (⟨18, by decide⟩,6), (⟨1, by decide⟩,1), (⟨10, by decide⟩,3), (⟨13, by decide⟩,4), (⟨20, by decide⟩,7), (⟨6, by decide⟩,2)]⟩,
  ⟨(121/30), [(⟨15, by decide⟩,4), (⟨5, by decide⟩,1), (⟨9, by decide⟩,2), (⟨12, by decide⟩,3), (⟨17, by decide⟩,5), (⟨4, by decide⟩,1), (⟨19, by decide⟩,6), (⟨8, by decide⟩,2), (⟨14, by decide⟩,4), (⟨3, by decide⟩,1), (⟨11, by decide⟩,3), (⟨7, by decide⟩,2), (⟨16, by decide⟩,5), (⟨2, by decide⟩,1), (⟨18, by decide⟩,6), (⟨1, by decide⟩,1), (⟨10, by decide⟩,3), (⟨13, by decide⟩,4), (⟨20, by decide⟩,7), (⟨6, by decide⟩,2)]⟩,
  ⟨(81/20), [(⟨15, by decide⟩,4), (⟨5, by decide⟩,1), (⟨9, by decide⟩,2), (⟨12, by decide⟩,3), (⟨17, by decide⟩,5), (⟨4, by decide⟩,1), (⟨19, by decide⟩,6), (⟨8, by decide⟩,2), (⟨14, by decide⟩,4), (⟨3, by decide⟩,1), (⟨11, by decide⟩,3), (⟨7, by decide⟩,2), (⟨16, by decide⟩,5), (⟨2, by decide⟩,1), (⟨18, by decide⟩,6), (⟨10, by decide⟩,3), (⟨1, by decide⟩,1), (⟨13, by decide⟩,4), (⟨20, by decide⟩,7), (⟨6, by decide⟩,2)]⟩,
  ⟨(41/10), [(⟨15, by decide⟩,4), (⟨9, by decide⟩,2), (⟨5, by decide⟩,1), (⟨12, by decide⟩,3), (⟨17, by decide⟩,5), (⟨4, by decide⟩,1), (⟨19, by decide⟩,6), (⟨8, by decide⟩,2), (⟨14, by decide⟩,4), (⟨11, by decide⟩,3), (⟨3, by decide⟩,1), (⟨7, by decide⟩,2), (⟨16, by decide⟩,5), (⟨2, by decide⟩,1), (⟨18, by decide⟩,6), (⟨10, by decide⟩,3), (⟨13, by decide⟩,4), (⟨1, by decide⟩,1), (⟨20, by decide⟩,7), (⟨6, by decide⟩,2)]⟩,
  ⟨(783/190), [(⟨15, by decide⟩,4), (⟨9, by decide⟩,2), (⟨5, by decide⟩,1), (⟨12, by decide⟩,3), (⟨17, by decide⟩,5), (⟨19, by decide⟩,6), (⟨4, by decide⟩,1), (⟨8, by decide⟩,2), (⟨14, by decide⟩,4), (⟨11, by decide⟩,3), (⟨3, by decide⟩,1), (⟨16, by decide⟩,5), (⟨7, by decide⟩,2), (⟨2, by decide⟩,1), (⟨18, by decide⟩,6), (⟨13, by decide⟩,4), (⟨10, by decide⟩,3), (⟨1, by decide⟩,1), (⟨20, by decide⟩,7), (⟨6, by decide⟩,2)]⟩,
  ⟨(21/5), [(⟨15, by decide⟩,4), (⟨9, by decide⟩,2), (⟨5, by decide⟩,1), (⟨12, by decide⟩,3), (⟨17, by decide⟩,5), (⟨19, by decide⟩,6), (⟨4, by decide⟩,1), (⟨8, by decide⟩,2), (⟨14, by decide⟩,4), (⟨11, by decide⟩,3), (⟨3, by decide⟩,1), (⟨16, by decide⟩,5), (⟨7, by decide⟩,2), (⟨2, by decide⟩,1), (⟨18, by decide⟩,6), (⟨13, by decide⟩,4), (⟨10, by decide⟩,3), (⟨20, by decide⟩,7), (⟨1, by decide⟩,1), (⟨6, by decide⟩,2)]⟩,
  ⟨(297/70), [(⟨15, by decide⟩,4), (⟨9, by decide⟩,2), (⟨5, by decide⟩,1), (⟨12, by decide⟩,3), (⟨17, by decide⟩,5), (⟨19, by decide⟩,6), (⟨4, by decide⟩,1), (⟨8, by decide⟩,2), (⟨14, by decide⟩,4), (⟨11, by decide⟩,3), (⟨3, by decide⟩,1), (⟨16, by decide⟩,5), (⟨7, by decide⟩,2), (⟨2, by decide⟩,1), (⟨18, by decide⟩,6), (⟨13, by decide⟩,4), (⟨20, by decide⟩,7), (⟨10, by decide⟩,3), (⟨1, by decide⟩,1), (⟨6, by decide⟩,2)]⟩,
  ⟨(43/10), [(⟨15, by decide⟩,4), (⟨9, by decide⟩,2), (⟨5, by decide⟩,1), (⟨12, by decide⟩,3), (⟨17, by decide⟩,5), (⟨19, by decide⟩,6), (⟨4, by decide⟩,1), (⟨8, by decide⟩,2), (⟨14, by decide⟩,4), (⟨11, by decide⟩,3), (⟨3, by decide⟩,1), (⟨16, by decide⟩,5), (⟨7, by decide⟩,2), (⟨2, by decide⟩,1), (⟨18, by decide⟩,6), (⟨20, by decide⟩,7), (⟨13, by decide⟩,4), (⟨10, by decide⟩,3), (⟨1, by decide⟩,1), (⟨6, by decide⟩,2)]⟩
]
private theorem ramseyCells21Part11_checked :
    ramseyCellCheck 33 (3/10) (45/7) (43/10) (⟨0, by decide⟩ : Fin 21) (159/40)
      ramseyCells21Part11 = true := by decide +kernel

private def ramseyCells21Part12 : List (RamseyCell 21) := [
  ⟨(69/16), [(⟨9, by decide⟩,2), (⟨5, by decide⟩,1), (⟨12, by decide⟩,3), (⟨17, by decide⟩,5), (⟨19, by decide⟩,6), (⟨4, by decide⟩,1), (⟨8, by decide⟩,2), (⟨14, by decide⟩,4), (⟨11, by decide⟩,3), (⟨3, by decide⟩,1), (⟨16, by decide⟩,5), (⟨7, by decide⟩,2), (⟨2, by decide⟩,1), (⟨18, by decide⟩,6), (⟨20, by decide⟩,7), (⟨13, by decide⟩,4), (⟨10, by decide⟩,3), (⟨1, by decide⟩,1), (⟨6, by decide⟩,2), (⟨15, by decide⟩,5)]⟩,
  ⟨(303/70), [(⟨9, by decide⟩,2), (⟨5, by decide⟩,1), (⟨12, by decide⟩,3), (⟨17, by decide⟩,5), (⟨19, by decide⟩,6), (⟨4, by decide⟩,1), (⟨8, by decide⟩,2), (⟨14, by decide⟩,4), (⟨11, by decide⟩,3), (⟨3, by decide⟩,1), (⟨16, by decide⟩,5), (⟨7, by decide⟩,2), (⟨18, by decide⟩,6), (⟨2, by decide⟩,1), (⟨20, by decide⟩,7), (⟨13, by decide⟩,4), (⟨10, by decide⟩,3), (⟨1, by decide⟩,1), (⟨6, by decide⟩,2), (⟨15, by decide⟩,5)]⟩,
  ⟨(22/5), [(⟨9, by decide⟩,2), (⟨12, by decide⟩,3), (⟨5, by decide⟩,1), (⟨17, by decide⟩,5), (⟨19, by decide⟩,6), (⟨4, by decide⟩,1), (⟨8, by decide⟩,2), (⟨14, by decide⟩,4), (⟨11, by decide⟩,3), (⟨3, by decide⟩,1), (⟨16, by decide⟩,5), (⟨7, by decide⟩,2), (⟨18, by decide⟩,6), (⟨2, by decide⟩,1), (⟨20, by decide⟩,7), (⟨13, by decide⟩,4), (⟨10, by decide⟩,3), (⟨1, by decide⟩,1), (⟨6, by decide⟩,2), (⟨15, by decide⟩,5)]⟩,
  ⟨(579/130), [(⟨9, by decide⟩,2), (⟨12, by decide⟩,3), (⟨17, by decide⟩,5), (⟨5, by decide⟩,1), (⟨19, by decide⟩,6), (⟨4, by decide⟩,1), (⟨14, by decide⟩,4), (⟨8, by decide⟩,2), (⟨11, by decide⟩,3), (⟨3, by decide⟩,1), (⟨16, by decide⟩,5), (⟨7, by decide⟩,2), (⟨18, by decide⟩,6), (⟨20, by decide⟩,7), (⟨2, by decide⟩,1), (⟨13, by decide⟩,4), (⟨10, by decide⟩,3), (⟨1, by decide⟩,1), (⟨6, by decide⟩,2), (⟨15, by decide⟩,5)]⟩,
  ⟨(9/2), [(⟨9, by decide⟩,2), (⟨12, by decide⟩,3), (⟨17, by decide⟩,5), (⟨5, by decide⟩,1), (⟨19, by decide⟩,6), (⟨4, by decide⟩,1), (⟨14, by decide⟩,4), (⟨8, by decide⟩,2), (⟨11, by decide⟩,3), (⟨16, by decide⟩,5), (⟨3, by decide⟩,1), (⟨7, by decide⟩,2), (⟨18, by decide⟩,6), (⟨20, by decide⟩,7), (⟨2, by decide⟩,1), (⟨13, by decide⟩,4), (⟨10, by decide⟩,3), (⟨1, by decide⟩,1), (⟨6, by decide⟩,2), (⟨15, by decide⟩,5)]⟩,
  ⟨(183/40), [(⟨9, by decide⟩,2), (⟨17, by decide⟩,5), (⟨12, by decide⟩,3), (⟨5, by decide⟩,1), (⟨19, by decide⟩,6), (⟨14, by decide⟩,4), (⟨4, by decide⟩,1), (⟨8, by decide⟩,2), (⟨11, by decide⟩,3), (⟨16, by decide⟩,5), (⟨3, by decide⟩,1), (⟨18, by decide⟩,6), (⟨7, by decide⟩,2), (⟨20, by decide⟩,7), (⟨13, by decide⟩,4), (⟨2, by decide⟩,1), (⟨10, by decide⟩,3), (⟨6, by decide⟩,2), (⟨1, by decide⟩,1), (⟨15, by decide⟩,5)]⟩,
  ⟨(321/70), [(⟨17, by decide⟩,5), (⟨9, by decide⟩,2), (⟨12, by decide⟩,3), (⟨5, by decide⟩,1), (⟨19, by decide⟩,6), (⟨14, by decide⟩,4), (⟨4, by decide⟩,1), (⟨8, by decide⟩,2), (⟨11, by decide⟩,3), (⟨16, by decide⟩,5), (⟨3, by decide⟩,1), (⟨18, by decide⟩,6), (⟨7, by decide⟩,2), (⟨20, by decide⟩,7), (⟨13, by decide⟩,4), (⟨2, by decide⟩,1), (⟨10, by decide⟩,3), (⟨6, by decide⟩,2), (⟨1, by decide⟩,1), (⟨15, by decide⟩,5)]⟩,
  ⟨(597/130), [(⟨17, by decide⟩,5), (⟨9, by decide⟩,2), (⟨12, by decide⟩,3), (⟨19, by decide⟩,6), (⟨5, by decide⟩,1), (⟨14, by decide⟩,4), (⟨4, by decide⟩,1), (⟨8, by decide⟩,2), (⟨11, by decide⟩,3), (⟨16, by decide⟩,5), (⟨3, by decide⟩,1), (⟨18, by decide⟩,6), (⟨7, by decide⟩,2), (⟨20, by decide⟩,7), (⟨13, by decide⟩,4), (⟨2, by decide⟩,1), (⟨10, by decide⟩,3), (⟨6, by decide⟩,2), (⟨1, by decide⟩,1), (⟨15, by decide⟩,5)]⟩,
  ⟨(783/170), [(⟨17, by decide⟩,5), (⟨9, by decide⟩,2), (⟨12, by decide⟩,3), (⟨19, by decide⟩,6), (⟨5, by decide⟩,1), (⟨14, by decide⟩,4), (⟨4, by decide⟩,1), (⟨8, by decide⟩,2), (⟨11, by decide⟩,3), (⟨16, by decide⟩,5), (⟨3, by decide⟩,1), (⟨18, by decide⟩,6), (⟨20, by decide⟩,7), (⟨7, by decide⟩,2), (⟨13, by decide⟩,4), (⟨2, by decide⟩,1), (⟨10, by decide⟩,3), (⟨6, by decide⟩,2), (⟨1, by decide⟩,1), (⟨15, by decide⟩,5)]⟩,
  ⟨(162/35), [(⟨9, by decide⟩,2), (⟨12, by decide⟩,3), (⟨19, by decide⟩,6), (⟨5, by decide⟩,1), (⟨14, by decide⟩,4), (⟨4, by decide⟩,1), (⟨8, by decide⟩,2), (⟨11, by decide⟩,3), (⟨16, by decide⟩,5), (⟨3, by decide⟩,1), (⟨18, by decide⟩,6), (⟨20, by decide⟩,7), (⟨7, by decide⟩,2), (⟨13, by decide⟩,4), (⟨2, by decide⟩,1), (⟨10, by decide⟩,3), (⟨6, by decide⟩,2), (⟨1, by decide⟩,1), (⟨15, by decide⟩,5), (⟨17, by decide⟩,6)]⟩
]
private theorem ramseyCells21Part12_checked :
    ramseyCellCheck 33 (3/10) (45/7) (162/35) (⟨0, by decide⟩ : Fin 21) (43/10)
      ramseyCells21Part12 = true := by decide +kernel

private def ramseyCells21Part13 : List (RamseyCell 21) := [
  ⟨(139/30), [(⟨9, by decide⟩,2), (⟨12, by decide⟩,3), (⟨19, by decide⟩,6), (⟨5, by decide⟩,1), (⟨14, by decide⟩,4), (⟨4, by decide⟩,1), (⟨8, by decide⟩,2), (⟨11, by decide⟩,3), (⟨16, by decide⟩,5), (⟨3, by decide⟩,1), (⟨18, by decide⟩,6), (⟨20, by decide⟩,7), (⟨7, by decide⟩,2), (⟨13, by decide⟩,4), (⟨2, by decide⟩,1), (⟨10, by decide⟩,3), (⟨6, by decide⟩,2), (⟨15, by decide⟩,5), (⟨1, by decide⟩,1), (⟨17, by decide⟩,6)]⟩,
  ⟨(93/20), [(⟨12, by decide⟩,3), (⟨19, by decide⟩,6), (⟨5, by decide⟩,1), (⟨14, by decide⟩,4), (⟨4, by decide⟩,1), (⟨8, by decide⟩,2), (⟨11, by decide⟩,3), (⟨16, by decide⟩,5), (⟨3, by decide⟩,1), (⟨18, by decide⟩,6), (⟨20, by decide⟩,7), (⟨7, by decide⟩,2), (⟨13, by decide⟩,4), (⟨2, by decide⟩,1), (⟨10, by decide⟩,3), (⟨6, by decide⟩,2), (⟨15, by decide⟩,5), (⟨1, by decide⟩,1), (⟨17, by decide⟩,6), (⟨9, by decide⟩,3)]⟩,
  ⟨(47/10), [(⟨19, by decide⟩,6), (⟨5, by decide⟩,1), (⟨14, by decide⟩,4), (⟨8, by decide⟩,2), (⟨4, by decide⟩,1), (⟨11, by decide⟩,3), (⟨16, by decide⟩,5), (⟨3, by decide⟩,1), (⟨18, by decide⟩,6), (⟨20, by decide⟩,7), (⟨7, by decide⟩,2), (⟨13, by decide⟩,4), (⟨10, by decide⟩,3), (⟨2, by decide⟩,1), (⟨6, by decide⟩,2), (⟨15, by decide⟩,5), (⟨1, by decide⟩,1), (⟨17, by decide⟩,6), (⟨9, by decide⟩,3), (⟨12, by decide⟩,4)]⟩,
  ⟨(897/190), [(⟨19, by decide⟩,6), (⟨5, by decide⟩,1), (⟨14, by decide⟩,4), (⟨8, by decide⟩,2), (⟨4, by decide⟩,1), (⟨11, by decide⟩,3), (⟨16, by decide⟩,5), (⟨18, by decide⟩,6), (⟨3, by decide⟩,1), (⟨20, by decide⟩,7), (⟨7, by decide⟩,2), (⟨13, by decide⟩,4), (⟨10, by decide⟩,3), (⟨2, by decide⟩,1), (⟨15, by decide⟩,5), (⟨6, by decide⟩,2), (⟨1, by decide⟩,1), (⟨17, by decide⟩,6), (⟨12, by decide⟩,4), (⟨9, by decide⟩,3)]⟩,
  ⟨(807/170), [(⟨5, by decide⟩,1), (⟨14, by decide⟩,4), (⟨8, by decide⟩,2), (⟨4, by decide⟩,1), (⟨11, by decide⟩,3), (⟨16, by decide⟩,5), (⟨18, by decide⟩,6), (⟨3, by decide⟩,1), (⟨20, by decide⟩,7), (⟨7, by decide⟩,2), (⟨13, by decide⟩,4), (⟨10, by decide⟩,3), (⟨2, by decide⟩,1), (⟨15, by decide⟩,5), (⟨6, by decide⟩,2), (⟨1, by decide⟩,1), (⟨17, by decide⟩,6), (⟨12, by decide⟩,4), (⟨9, by decide⟩,3), (⟨19, by decide⟩,7)]⟩,
  ⟨(24/5), [(⟨5, by decide⟩,1), (⟨14, by decide⟩,4), (⟨8, by decide⟩,2), (⟨4, by decide⟩,1), (⟨11, by decide⟩,3), (⟨16, by decide⟩,5), (⟨18, by decide⟩,6), (⟨20, by decide⟩,7), (⟨3, by decide⟩,1), (⟨7, by decide⟩,2), (⟨13, by decide⟩,4), (⟨10, by decide⟩,3), (⟨2, by decide⟩,1), (⟨15, by decide⟩,5), (⟨6, by decide⟩,2), (⟨1, by decide⟩,1), (⟨17, by decide⟩,6), (⟨12, by decide⟩,4), (⟨9, by decide⟩,3), (⟨19, by decide⟩,7)]⟩,
  ⟨(339/70), [(⟨5, by decide⟩,1), (⟨14, by decide⟩,4), (⟨8, by decide⟩,2), (⟨4, by decide⟩,1), (⟨11, by decide⟩,3), (⟨16, by decide⟩,5), (⟨18, by decide⟩,6), (⟨20, by decide⟩,7), (⟨3, by decide⟩,1), (⟨7, by decide⟩,2), (⟨13, by decide⟩,4), (⟨10, by decide⟩,3), (⟨2, by decide⟩,1), (⟨15, by decide⟩,5), (⟨6, by decide⟩,2), (⟨1, by decide⟩,1), (⟨17, by decide⟩,6), (⟨12, by decide⟩,4), (⟨19, by decide⟩,7), (⟨9, by decide⟩,3)]⟩,
  ⟨(393/80), [(⟨5, by decide⟩,1), (⟨14, by decide⟩,4), (⟨8, by decide⟩,2), (⟨4, by decide⟩,1), (⟨11, by decide⟩,3), (⟨16, by decide⟩,5), (⟨18, by decide⟩,6), (⟨20, by decide⟩,7), (⟨3, by decide⟩,1), (⟨7, by decide⟩,2), (⟨13, by decide⟩,4), (⟨10, by decide⟩,3), (⟨2, by decide⟩,1), (⟨15, by decide⟩,5), (⟨6, by decide⟩,2), (⟨1, by decide⟩,1), (⟨17, by decide⟩,6), (⟨19, by decide⟩,7), (⟨12, by decide⟩,4), (⟨9, by decide⟩,3)]⟩,
  ⟨(69/14), [(⟨5, by decide⟩,1), (⟨14, by decide⟩,4), (⟨8, by decide⟩,2), (⟨4, by decide⟩,1), (⟨11, by decide⟩,3), (⟨16, by decide⟩,5), (⟨18, by decide⟩,6), (⟨20, by decide⟩,7), (⟨3, by decide⟩,1), (⟨7, by decide⟩,2), (⟨13, by decide⟩,4), (⟨10, by decide⟩,3), (⟨2, by decide⟩,1), (⟨15, by decide⟩,5), (⟨6, by decide⟩,2), (⟨17, by decide⟩,6), (⟨1, by decide⟩,1), (⟨19, by decide⟩,7), (⟨12, by decide⟩,4), (⟨9, by decide⟩,3)]⟩,
  ⟨5, [(⟨5, by decide⟩,1), (⟨14, by decide⟩,4), (⟨8, by decide⟩,2), (⟨11, by decide⟩,3), (⟨4, by decide⟩,1), (⟨16, by decide⟩,5), (⟨18, by decide⟩,6), (⟨20, by decide⟩,7), (⟨3, by decide⟩,1), (⟨7, by decide⟩,2), (⟨13, by decide⟩,4), (⟨10, by decide⟩,3), (⟨2, by decide⟩,1), (⟨15, by decide⟩,5), (⟨6, by decide⟩,2), (⟨17, by decide⟩,6), (⟨1, by decide⟩,1), (⟨19, by decide⟩,7), (⟨12, by decide⟩,4), (⟨9, by decide⟩,3)]⟩
]
private theorem ramseyCells21Part13_checked :
    ramseyCellCheck 33 (3/10) (45/7) 5 (⟨0, by decide⟩ : Fin 21) (162/35)
      ramseyCells21Part13 = true := by decide +kernel

private def ramseyCells21Part14 : List (RamseyCell 21) := [
  ⟨(657/130), [(⟨5, by decide⟩,1), (⟨14, by decide⟩,4), (⟨8, by decide⟩,2), (⟨11, by decide⟩,3), (⟨16, by decide⟩,5), (⟨4, by decide⟩,1), (⟨18, by decide⟩,6), (⟨20, by decide⟩,7), (⟨3, by decide⟩,1), (⟨13, by decide⟩,4), (⟨7, by decide⟩,2), (⟨10, by decide⟩,3), (⟨2, by decide⟩,1), (⟨15, by decide⟩,5), (⟨6, by decide⟩,2), (⟨17, by decide⟩,6), (⟨19, by decide⟩,7), (⟨1, by decide⟩,1), (⟨12, by decide⟩,4), (⟨9, by decide⟩,3)]⟩,
  ⟨(51/10), [(⟨5, by decide⟩,1), (⟨14, by decide⟩,4), (⟨8, by decide⟩,2), (⟨11, by decide⟩,3), (⟨16, by decide⟩,5), (⟨4, by decide⟩,1), (⟨18, by decide⟩,6), (⟨20, by decide⟩,7), (⟨3, by decide⟩,1), (⟨13, by decide⟩,4), (⟨7, by decide⟩,2), (⟨10, by decide⟩,3), (⟨15, by decide⟩,5), (⟨2, by decide⟩,1), (⟨6, by decide⟩,2), (⟨17, by decide⟩,6), (⟨19, by decide⟩,7), (⟨1, by decide⟩,1), (⟨12, by decide⟩,4), (⟨9, by decide⟩,3)]⟩,
  ⟨(207/40), [(⟨14, by decide⟩,4), (⟨8, by decide⟩,2), (⟨16, by decide⟩,5), (⟨11, by decide⟩,3), (⟨4, by decide⟩,1), (⟨20, by decide⟩,7), (⟨18, by decide⟩,6), (⟨13, by decide⟩,4), (⟨3, by decide⟩,1), (⟨7, by decide⟩,2), (⟨10, by decide⟩,3), (⟨15, by decide⟩,5), (⟨2, by decide⟩,1), (⟨17, by decide⟩,6), (⟨6, by decide⟩,2), (⟨19, by decide⟩,7), (⟨12, by decide⟩,4), (⟨1, by decide⟩,1), (⟨9, by decide⟩,3), (⟨5, by decide⟩,2)]⟩,
  ⟨(363/70), [(⟨14, by decide⟩,4), (⟨16, by decide⟩,5), (⟨8, by decide⟩,2), (⟨11, by decide⟩,3), (⟨20, by decide⟩,7), (⟨4, by decide⟩,1), (⟨18, by decide⟩,6), (⟨13, by decide⟩,4), (⟨3, by decide⟩,1), (⟨7, by decide⟩,2), (⟨10, by decide⟩,3), (⟨15, by decide⟩,5), (⟨2, by decide⟩,1), (⟨17, by decide⟩,6), (⟨6, by decide⟩,2), (⟨19, by decide⟩,7), (⟨12, by decide⟩,4), (⟨1, by decide⟩,1), (⟨9, by decide⟩,3), (⟨5, by decide⟩,2)]⟩,
  ⟨(135/26), [(⟨14, by decide⟩,4), (⟨16, by decide⟩,5), (⟨8, by decide⟩,2), (⟨11, by decide⟩,3), (⟨20, by decide⟩,7), (⟨18, by decide⟩,6), (⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨3, by decide⟩,1), (⟨7, by decide⟩,2), (⟨10, by decide⟩,3), (⟨15, by decide⟩,5), (⟨2, by decide⟩,1), (⟨17, by decide⟩,6), (⟨6, by decide⟩,2), (⟨19, by decide⟩,7), (⟨12, by decide⟩,4), (⟨1, by decide⟩,1), (⟨9, by decide⟩,3), (⟨5, by decide⟩,2)]⟩,
  ⟨(183/35), [(⟨14, by decide⟩,4), (⟨16, by decide⟩,5), (⟨8, by decide⟩,2), (⟨11, by decide⟩,3), (⟨20, by decide⟩,7), (⟨18, by decide⟩,6), (⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨3, by decide⟩,1), (⟨7, by decide⟩,2), (⟨10, by decide⟩,3), (⟨15, by decide⟩,5), (⟨2, by decide⟩,1), (⟨17, by decide⟩,6), (⟨19, by decide⟩,7), (⟨6, by decide⟩,2), (⟨12, by decide⟩,4), (⟨1, by decide⟩,1), (⟨9, by decide⟩,3), (⟨5, by decide⟩,2)]⟩,
  ⟨(21/4), [(⟨16, by decide⟩,5), (⟨8, by decide⟩,2), (⟨11, by decide⟩,3), (⟨20, by decide⟩,7), (⟨18, by decide⟩,6), (⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨3, by decide⟩,1), (⟨7, by decide⟩,2), (⟨10, by decide⟩,3), (⟨15, by decide⟩,5), (⟨2, by decide⟩,1), (⟨17, by decide⟩,6), (⟨19, by decide⟩,7), (⟨6, by decide⟩,2), (⟨12, by decide⟩,4), (⟨1, by decide⟩,1), (⟨9, by decide⟩,3), (⟨5, by decide⟩,2), (⟨14, by decide⟩,5)]⟩,
  ⟨(53/10), [(⟨16, by decide⟩,5), (⟨8, by decide⟩,2), (⟨11, by decide⟩,3), (⟨20, by decide⟩,7), (⟨18, by decide⟩,6), (⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨10, by decide⟩,3), (⟨15, by decide⟩,5), (⟨2, by decide⟩,1), (⟨17, by decide⟩,6), (⟨19, by decide⟩,7), (⟨6, by decide⟩,2), (⟨12, by decide⟩,4), (⟨9, by decide⟩,3), (⟨1, by decide⟩,1), (⟨5, by decide⟩,2), (⟨14, by decide⟩,5)]⟩,
  ⟨(909/170), [(⟨16, by decide⟩,5), (⟨11, by decide⟩,3), (⟨8, by decide⟩,2), (⟨20, by decide⟩,7), (⟨18, by decide⟩,6), (⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨10, by decide⟩,3), (⟨15, by decide⟩,5), (⟨17, by decide⟩,6), (⟨2, by decide⟩,1), (⟨19, by decide⟩,7), (⟨6, by decide⟩,2), (⟨12, by decide⟩,4), (⟨9, by decide⟩,3), (⟨1, by decide⟩,1), (⟨14, by decide⟩,5), (⟨5, by decide⟩,2)]⟩,
  ⟨(107/20), [(⟨16, by decide⟩,5), (⟨11, by decide⟩,3), (⟨8, by decide⟩,2), (⟨20, by decide⟩,7), (⟨18, by decide⟩,6), (⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨10, by decide⟩,3), (⟨15, by decide⟩,5), (⟨17, by decide⟩,6), (⟨19, by decide⟩,7), (⟨2, by decide⟩,1), (⟨6, by decide⟩,2), (⟨12, by decide⟩,4), (⟨9, by decide⟩,3), (⟨1, by decide⟩,1), (⟨14, by decide⟩,5), (⟨5, by decide⟩,2)]⟩
]
private theorem ramseyCells21Part14_checked :
    ramseyCellCheck 33 (3/10) (45/7) (107/20) (⟨0, by decide⟩ : Fin 21) 5
      ramseyCells21Part14 = true := by decide +kernel

private def ramseyCells21Part15 : List (RamseyCell 21) := [
  ⟨(161/30), [(⟨16, by decide⟩,5), (⟨11, by decide⟩,3), (⟨20, by decide⟩,7), (⟨8, by decide⟩,2), (⟨18, by decide⟩,6), (⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨10, by decide⟩,3), (⟨15, by decide⟩,5), (⟨17, by decide⟩,6), (⟨19, by decide⟩,7), (⟨2, by decide⟩,1), (⟨6, by decide⟩,2), (⟨12, by decide⟩,4), (⟨9, by decide⟩,3), (⟨1, by decide⟩,1), (⟨14, by decide⟩,5), (⟨5, by decide⟩,2)]⟩,
  ⟨(27/5), [(⟨16, by decide⟩,5), (⟨20, by decide⟩,7), (⟨11, by decide⟩,3), (⟨8, by decide⟩,2), (⟨18, by decide⟩,6), (⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨10, by decide⟩,3), (⟨15, by decide⟩,5), (⟨17, by decide⟩,6), (⟨19, by decide⟩,7), (⟨2, by decide⟩,1), (⟨6, by decide⟩,2), (⟨12, by decide⟩,4), (⟨9, by decide⟩,3), (⟨1, by decide⟩,1), (⟨14, by decide⟩,5), (⟨5, by decide⟩,2)]⟩,
  ⟨(381/70), [(⟨16, by decide⟩,5), (⟨20, by decide⟩,7), (⟨11, by decide⟩,3), (⟨18, by decide⟩,6), (⟨8, by decide⟩,2), (⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨10, by decide⟩,3), (⟨15, by decide⟩,5), (⟨17, by decide⟩,6), (⟨19, by decide⟩,7), (⟨2, by decide⟩,1), (⟨6, by decide⟩,2), (⟨12, by decide⟩,4), (⟨9, by decide⟩,3), (⟨1, by decide⟩,1), (⟨14, by decide⟩,5), (⟨5, by decide⟩,2)]⟩,
  ⟨(441/80), [(⟨16, by decide⟩,5), (⟨20, by decide⟩,7), (⟨18, by decide⟩,6), (⟨11, by decide⟩,3), (⟨8, by decide⟩,2), (⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨10, by decide⟩,3), (⟨15, by decide⟩,5), (⟨17, by decide⟩,6), (⟨19, by decide⟩,7), (⟨2, by decide⟩,1), (⟨6, by decide⟩,2), (⟨12, by decide⟩,4), (⟨9, by decide⟩,3), (⟨1, by decide⟩,1), (⟨14, by decide⟩,5), (⟨5, by decide⟩,2)]⟩,
  ⟨(387/70), [(⟨20, by decide⟩,7), (⟨18, by decide⟩,6), (⟨11, by decide⟩,3), (⟨8, by decide⟩,2), (⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨10, by decide⟩,3), (⟨15, by decide⟩,5), (⟨17, by decide⟩,6), (⟨19, by decide⟩,7), (⟨2, by decide⟩,1), (⟨6, by decide⟩,2), (⟨12, by decide⟩,4), (⟨9, by decide⟩,3), (⟨1, by decide⟩,1), (⟨14, by decide⟩,5), (⟨5, by decide⟩,2), (⟨16, by decide⟩,6)]⟩,
  ⟨(111/20), [(⟨20, by decide⟩,7), (⟨18, by decide⟩,6), (⟨11, by decide⟩,3), (⟨8, by decide⟩,2), (⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨7, by decide⟩,2), (⟨10, by decide⟩,3), (⟨3, by decide⟩,1), (⟨15, by decide⟩,5), (⟨17, by decide⟩,6), (⟨19, by decide⟩,7), (⟨2, by decide⟩,1), (⟨6, by decide⟩,2), (⟨12, by decide⟩,4), (⟨9, by decide⟩,3), (⟨1, by decide⟩,1), (⟨14, by decide⟩,5), (⟨5, by decide⟩,2), (⟨16, by decide⟩,6)]⟩,
  ⟨(28/5), [(⟨18, by decide⟩,6), (⟨11, by decide⟩,3), (⟨8, by decide⟩,2), (⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨7, by decide⟩,2), (⟨10, by decide⟩,3), (⟨3, by decide⟩,1), (⟨15, by decide⟩,5), (⟨17, by decide⟩,6), (⟨19, by decide⟩,7), (⟨2, by decide⟩,1), (⟨6, by decide⟩,2), (⟨12, by decide⟩,4), (⟨9, by decide⟩,3), (⟨1, by decide⟩,1), (⟨14, by decide⟩,5), (⟨5, by decide⟩,2), (⟨16, by decide⟩,6), (⟨20, by decide⟩,8)]⟩,
  ⟨(147/26), [(⟨11, by decide⟩,3), (⟨8, by decide⟩,2), (⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨7, by decide⟩,2), (⟨10, by decide⟩,3), (⟨15, by decide⟩,5), (⟨3, by decide⟩,1), (⟨17, by decide⟩,6), (⟨19, by decide⟩,7), (⟨2, by decide⟩,1), (⟨12, by decide⟩,4), (⟨6, by decide⟩,2), (⟨9, by decide⟩,3), (⟨1, by decide⟩,1), (⟨14, by decide⟩,5), (⟨5, by decide⟩,2), (⟨16, by decide⟩,6), (⟨20, by decide⟩,8), (⟨18, by decide⟩,7)]⟩,
  ⟨(57/10), [(⟨11, by decide⟩,3), (⟨8, by decide⟩,2), (⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨7, by decide⟩,2), (⟨10, by decide⟩,3), (⟨15, by decide⟩,5), (⟨3, by decide⟩,1), (⟨17, by decide⟩,6), (⟨19, by decide⟩,7), (⟨2, by decide⟩,1), (⟨12, by decide⟩,4), (⟨6, by decide⟩,2), (⟨9, by decide⟩,3), (⟨14, by decide⟩,5), (⟨1, by decide⟩,1), (⟨5, by decide⟩,2), (⟨16, by decide⟩,6), (⟨20, by decide⟩,8), (⟨18, by decide⟩,7)]⟩,
  ⟨(231/40), [(⟨8, by decide⟩,2), (⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨7, by decide⟩,2), (⟨15, by decide⟩,5), (⟨10, by decide⟩,3), (⟨3, by decide⟩,1), (⟨19, by decide⟩,7), (⟨17, by decide⟩,6), (⟨12, by decide⟩,4), (⟨2, by decide⟩,1), (⟨6, by decide⟩,2), (⟨9, by decide⟩,3), (⟨14, by decide⟩,5), (⟨1, by decide⟩,1), (⟨20, by decide⟩,8), (⟨16, by decide⟩,6), (⟨5, by decide⟩,2), (⟨18, by decide⟩,7), (⟨11, by decide⟩,4)]⟩
]
private theorem ramseyCells21Part15_checked :
    ramseyCellCheck 33 (3/10) (45/7) (231/40) (⟨0, by decide⟩ : Fin 21) (107/20)
      ramseyCells21Part15 = true := by decide +kernel

private def ramseyCells21Part16 : List (RamseyCell 21) := [
  ⟨(81/14), [(⟨8, by decide⟩,2), (⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨15, by decide⟩,5), (⟨7, by decide⟩,2), (⟨10, by decide⟩,3), (⟨19, by decide⟩,7), (⟨3, by decide⟩,1), (⟨17, by decide⟩,6), (⟨12, by decide⟩,4), (⟨2, by decide⟩,1), (⟨6, by decide⟩,2), (⟨9, by decide⟩,3), (⟨14, by decide⟩,5), (⟨1, by decide⟩,1), (⟨20, by decide⟩,8), (⟨16, by decide⟩,6), (⟨5, by decide⟩,2), (⟨18, by decide⟩,7), (⟨11, by decide⟩,4)]⟩,
  ⟨(753/130), [(⟨8, by decide⟩,2), (⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨15, by decide⟩,5), (⟨7, by decide⟩,2), (⟨10, by decide⟩,3), (⟨19, by decide⟩,7), (⟨17, by decide⟩,6), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨2, by decide⟩,1), (⟨6, by decide⟩,2), (⟨9, by decide⟩,3), (⟨14, by decide⟩,5), (⟨1, by decide⟩,1), (⟨20, by decide⟩,8), (⟨16, by decide⟩,6), (⟨5, by decide⟩,2), (⟨18, by decide⟩,7), (⟨11, by decide⟩,4)]⟩,
  ⟨(117/20), [(⟨8, by decide⟩,2), (⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨15, by decide⟩,5), (⟨7, by decide⟩,2), (⟨10, by decide⟩,3), (⟨19, by decide⟩,7), (⟨17, by decide⟩,6), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨2, by decide⟩,1), (⟨6, by decide⟩,2), (⟨9, by decide⟩,3), (⟨14, by decide⟩,5), (⟨1, by decide⟩,1), (⟨20, by decide⟩,8), (⟨16, by decide⟩,6), (⟨18, by decide⟩,7), (⟨5, by decide⟩,2), (⟨11, by decide⟩,4)]⟩,
  ⟨(1113/190), [(⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨15, by decide⟩,5), (⟨7, by decide⟩,2), (⟨10, by decide⟩,3), (⟨19, by decide⟩,7), (⟨17, by decide⟩,6), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨9, by decide⟩,3), (⟨14, by decide⟩,5), (⟨1, by decide⟩,1), (⟨20, by decide⟩,8), (⟨16, by decide⟩,6), (⟨18, by decide⟩,7), (⟨5, by decide⟩,2), (⟨11, by decide⟩,4), (⟨8, by decide⟩,3)]⟩,
  ⟨(59/10), [(⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨15, by decide⟩,5), (⟨7, by decide⟩,2), (⟨10, by decide⟩,3), (⟨19, by decide⟩,7), (⟨17, by decide⟩,6), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨9, by decide⟩,3), (⟨14, by decide⟩,5), (⟨20, by decide⟩,8), (⟨1, by decide⟩,1), (⟨16, by decide⟩,6), (⟨18, by decide⟩,7), (⟨5, by decide⟩,2), (⟨11, by decide⟩,4), (⟨8, by decide⟩,3)]⟩,
  ⟨(1011/170), [(⟨13, by decide⟩,4), (⟨4, by decide⟩,1), (⟨15, by decide⟩,5), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨19, by decide⟩,7), (⟨17, by decide⟩,6), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨9, by decide⟩,3), (⟨14, by decide⟩,5), (⟨20, by decide⟩,8), (⟨16, by decide⟩,6), (⟨1, by decide⟩,1), (⟨18, by decide⟩,7), (⟨5, by decide⟩,2), (⟨11, by decide⟩,4), (⟨8, by decide⟩,3)]⟩,
  ⟨(119/20), [(⟨13, by decide⟩,4), (⟨4, by decide⟩,1), (⟨15, by decide⟩,5), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨19, by decide⟩,7), (⟨17, by decide⟩,6), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨9, by decide⟩,3), (⟨14, by decide⟩,5), (⟨20, by decide⟩,8), (⟨16, by decide⟩,6), (⟨18, by decide⟩,7), (⟨1, by decide⟩,1), (⟨5, by decide⟩,2), (⟨11, by decide⟩,4), (⟨8, by decide⟩,3)]⟩,
  ⟨(179/30), [(⟨13, by decide⟩,4), (⟨4, by decide⟩,1), (⟨15, by decide⟩,5), (⟨10, by decide⟩,3), (⟨19, by decide⟩,7), (⟨7, by decide⟩,2), (⟨17, by decide⟩,6), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨9, by decide⟩,3), (⟨14, by decide⟩,5), (⟨20, by decide⟩,8), (⟨16, by decide⟩,6), (⟨18, by decide⟩,7), (⟨1, by decide⟩,1), (⟨5, by decide⟩,2), (⟨11, by decide⟩,4), (⟨8, by decide⟩,3)]⟩,
  ⟨6, [(⟨13, by decide⟩,4), (⟨4, by decide⟩,1), (⟨15, by decide⟩,5), (⟨19, by decide⟩,7), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨17, by decide⟩,6), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨9, by decide⟩,3), (⟨14, by decide⟩,5), (⟨20, by decide⟩,8), (⟨16, by decide⟩,6), (⟨18, by decide⟩,7), (⟨1, by decide⟩,1), (⟨5, by decide⟩,2), (⟨11, by decide⟩,4), (⟨8, by decide⟩,3)]⟩,
  ⟨(423/70), [(⟨13, by decide⟩,4), (⟨4, by decide⟩,1), (⟨15, by decide⟩,5), (⟨19, by decide⟩,7), (⟨10, by decide⟩,3), (⟨17, by decide⟩,6), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨9, by decide⟩,3), (⟨14, by decide⟩,5), (⟨20, by decide⟩,8), (⟨16, by decide⟩,6), (⟨18, by decide⟩,7), (⟨1, by decide⟩,1), (⟨5, by decide⟩,2), (⟨11, by decide⟩,4), (⟨8, by decide⟩,3)]⟩
]
private theorem ramseyCells21Part16_checked :
    ramseyCellCheck 33 (3/10) (45/7) (423/70) (⟨0, by decide⟩ : Fin 21) (231/40)
      ramseyCells21Part16 = true := by decide +kernel

private def ramseyCells21Part17 : List (RamseyCell 21) := [
  ⟨(429/70), [(⟨13, by decide⟩,4), (⟨4, by decide⟩,1), (⟨15, by decide⟩,5), (⟨19, by decide⟩,7), (⟨17, by decide⟩,6), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨9, by decide⟩,3), (⟨14, by decide⟩,5), (⟨20, by decide⟩,8), (⟨16, by decide⟩,6), (⟨18, by decide⟩,7), (⟨1, by decide⟩,1), (⟨5, by decide⟩,2), (⟨11, by decide⟩,4), (⟨8, by decide⟩,3)]⟩,
  ⟨(31/5), [(⟨13, by decide⟩,4), (⟨4, by decide⟩,1), (⟨15, by decide⟩,5), (⟨19, by decide⟩,7), (⟨17, by decide⟩,6), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨6, by decide⟩,2), (⟨9, by decide⟩,3), (⟨2, by decide⟩,1), (⟨14, by decide⟩,5), (⟨20, by decide⟩,8), (⟨16, by decide⟩,6), (⟨18, by decide⟩,7), (⟨1, by decide⟩,1), (⟨5, by decide⟩,2), (⟨11, by decide⟩,4), (⟨8, by decide⟩,3)]⟩,
  ⟨(187/30), [(⟨13, by decide⟩,4), (⟨4, by decide⟩,1), (⟨15, by decide⟩,5), (⟨19, by decide⟩,7), (⟨17, by decide⟩,6), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨6, by decide⟩,2), (⟨9, by decide⟩,3), (⟨14, by decide⟩,5), (⟨2, by decide⟩,1), (⟨20, by decide⟩,8), (⟨16, by decide⟩,6), (⟨18, by decide⟩,7), (⟨1, by decide⟩,1), (⟨11, by decide⟩,4), (⟨5, by decide⟩,2), (⟨8, by decide⟩,3)]⟩,
  ⟨(813/130), [(⟨13, by decide⟩,4), (⟨4, by decide⟩,1), (⟨15, by decide⟩,5), (⟨19, by decide⟩,7), (⟨17, by decide⟩,6), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨6, by decide⟩,2), (⟨9, by decide⟩,3), (⟨14, by decide⟩,5), (⟨20, by decide⟩,8), (⟨2, by decide⟩,1), (⟨16, by decide⟩,6), (⟨18, by decide⟩,7), (⟨1, by decide⟩,1), (⟨11, by decide⟩,4), (⟨5, by decide⟩,2), (⟨8, by decide⟩,3)]⟩,
  ⟨(63/10), [(⟨4, by decide⟩,1), (⟨15, by decide⟩,5), (⟨19, by decide⟩,7), (⟨17, by decide⟩,6), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨6, by decide⟩,2), (⟨9, by decide⟩,3), (⟨14, by decide⟩,5), (⟨20, by decide⟩,8), (⟨2, by decide⟩,1), (⟨16, by decide⟩,6), (⟨18, by decide⟩,7), (⟨1, by decide⟩,1), (⟨11, by decide⟩,4), (⟨5, by decide⟩,2), (⟨8, by decide⟩,3), (⟨13, by decide⟩,5)]⟩,
  ⟨(222/35), [(⟨19, by decide⟩,7), (⟨15, by decide⟩,5), (⟨4, by decide⟩,1), (⟨17, by decide⟩,6), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨6, by decide⟩,2), (⟨20, by decide⟩,8), (⟨14, by decide⟩,5), (⟨9, by decide⟩,3), (⟨2, by decide⟩,1), (⟨18, by decide⟩,7), (⟨16, by decide⟩,6), (⟨11, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,2), (⟨8, by decide⟩,3), (⟨13, by decide⟩,5)]⟩,
  ⟨(51/8), [(⟨19, by decide⟩,7), (⟨15, by decide⟩,5), (⟨4, by decide⟩,1), (⟨17, by decide⟩,6), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨20, by decide⟩,8), (⟨6, by decide⟩,2), (⟨14, by decide⟩,5), (⟨9, by decide⟩,3), (⟨2, by decide⟩,1), (⟨18, by decide⟩,7), (⟨16, by decide⟩,6), (⟨11, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,2), (⟨8, by decide⟩,3), (⟨13, by decide⟩,5)]⟩,
  ⟨(447/70), [(⟨19, by decide⟩,7), (⟨15, by decide⟩,5), (⟨4, by decide⟩,1), (⟨17, by decide⟩,6), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨20, by decide⟩,8), (⟨14, by decide⟩,5), (⟨6, by decide⟩,2), (⟨9, by decide⟩,3), (⟨18, by decide⟩,7), (⟨2, by decide⟩,1), (⟨16, by decide⟩,6), (⟨11, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,2), (⟨8, by decide⟩,3), (⟨13, by decide⟩,5)]⟩,
  ⟨(831/130), [(⟨19, by decide⟩,7), (⟨15, by decide⟩,5), (⟨4, by decide⟩,1), (⟨17, by decide⟩,6), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨20, by decide⟩,8), (⟨14, by decide⟩,5), (⟨6, by decide⟩,2), (⟨9, by decide⟩,3), (⟨18, by decide⟩,7), (⟨16, by decide⟩,6), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,2), (⟨8, by decide⟩,3), (⟨13, by decide⟩,5)]⟩,
  ⟨(129/20), [(⟨19, by decide⟩,7), (⟨15, by decide⟩,5), (⟨17, by decide⟩,6), (⟨4, by decide⟩,1), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨20, by decide⟩,8), (⟨14, by decide⟩,5), (⟨6, by decide⟩,2), (⟨9, by decide⟩,3), (⟨18, by decide⟩,7), (⟨16, by decide⟩,6), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,2), (⟨8, by decide⟩,3), (⟨13, by decide⟩,5)]⟩
]
private theorem ramseyCells21Part17_checked :
    ramseyCellCheck 33 (3/10) (45/7) (129/20) (⟨0, by decide⟩ : Fin 21) (423/70)
      ramseyCells21Part17 = true := by decide +kernel

private def ramseyCells21Part18 : List (RamseyCell 21) := [
  ⟨(1227/190), [(⟨19, by decide⟩,7), (⟨15, by decide⟩,5), (⟨17, by decide⟩,6), (⟨4, by decide⟩,1), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨20, by decide⟩,8), (⟨14, by decide⟩,5), (⟨6, by decide⟩,2), (⟨9, by decide⟩,3), (⟨18, by decide⟩,7), (⟨16, by decide⟩,6), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,3), (⟨13, by decide⟩,5)]⟩,
  ⟨(13/2), [(⟨15, by decide⟩,5), (⟨17, by decide⟩,6), (⟨4, by decide⟩,1), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨20, by decide⟩,8), (⟨14, by decide⟩,5), (⟨6, by decide⟩,2), (⟨9, by decide⟩,3), (⟨18, by decide⟩,7), (⟨16, by decide⟩,6), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,3), (⟨13, by decide⟩,5), (⟨19, by decide⟩,8)]⟩,
  ⟨(1113/170), [(⟨17, by decide⟩,6), (⟨4, by decide⟩,1), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨12, by decide⟩,4), (⟨3, by decide⟩,1), (⟨20, by decide⟩,8), (⟨14, by decide⟩,5), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨18, by decide⟩,7), (⟨16, by decide⟩,6), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,3), (⟨13, by decide⟩,5), (⟨19, by decide⟩,8), (⟨15, by decide⟩,6)]⟩,
  ⟨(131/20), [(⟨4, by decide⟩,1), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨12, by decide⟩,4), (⟨3, by decide⟩,1), (⟨20, by decide⟩,8), (⟨14, by decide⟩,5), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨18, by decide⟩,7), (⟨16, by decide⟩,6), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,3), (⟨13, by decide⟩,5), (⟨19, by decide⟩,8), (⟨15, by decide⟩,6), (⟨17, by decide⟩,7)]⟩,
  ⟨(197/30), [(⟨4, by decide⟩,1), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨12, by decide⟩,4), (⟨3, by decide⟩,1), (⟨20, by decide⟩,8), (⟨14, by decide⟩,5), (⟨9, by decide⟩,3), (⟨18, by decide⟩,7), (⟨6, by decide⟩,2), (⟨16, by decide⟩,6), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,3), (⟨13, by decide⟩,5), (⟨19, by decide⟩,8), (⟨15, by decide⟩,6), (⟨17, by decide⟩,7)]⟩,
  ⟨(33/5), [(⟨4, by decide⟩,1), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨12, by decide⟩,4), (⟨3, by decide⟩,1), (⟨20, by decide⟩,8), (⟨14, by decide⟩,5), (⟨18, by decide⟩,7), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨16, by decide⟩,6), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,3), (⟨13, by decide⟩,5), (⟨19, by decide⟩,8), (⟨15, by decide⟩,6), (⟨17, by decide⟩,7)]⟩,
  ⟨(93/14), [(⟨4, by decide⟩,1), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨12, by decide⟩,4), (⟨3, by decide⟩,1), (⟨20, by decide⟩,8), (⟨14, by decide⟩,5), (⟨18, by decide⟩,7), (⟨9, by decide⟩,3), (⟨16, by decide⟩,6), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,3), (⟨13, by decide⟩,5), (⟨19, by decide⟩,8), (⟨15, by decide⟩,6), (⟨17, by decide⟩,7)]⟩,
  ⟨(1137/170), [(⟨4, by decide⟩,1), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨12, by decide⟩,4), (⟨3, by decide⟩,1), (⟨20, by decide⟩,8), (⟨14, by decide⟩,5), (⟨18, by decide⟩,7), (⟨16, by decide⟩,6), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,3), (⟨13, by decide⟩,5), (⟨19, by decide⟩,8), (⟨15, by decide⟩,6), (⟨17, by decide⟩,7)]⟩,
  ⟨(471/70), [(⟨4, by decide⟩,1), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨12, by decide⟩,4), (⟨20, by decide⟩,8), (⟨3, by decide⟩,1), (⟨14, by decide⟩,5), (⟨18, by decide⟩,7), (⟨16, by decide⟩,6), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,3), (⟨13, by decide⟩,5), (⟨19, by decide⟩,8), (⟨15, by decide⟩,6), (⟨17, by decide⟩,7)]⟩,
  ⟨(34/5), [(⟨4, by decide⟩,1), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨12, by decide⟩,4), (⟨20, by decide⟩,8), (⟨3, by decide⟩,1), (⟨14, by decide⟩,5), (⟨18, by decide⟩,7), (⟨16, by decide⟩,6), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨5, by decide⟩,2), (⟨8, by decide⟩,3), (⟨1, by decide⟩,1), (⟨13, by decide⟩,5), (⟨19, by decide⟩,8), (⟨15, by decide⟩,6), (⟨17, by decide⟩,7)]⟩
]
private theorem ramseyCells21Part18_checked :
    ramseyCellCheck 33 (3/10) (45/7) (34/5) (⟨0, by decide⟩ : Fin 21) (129/20)
      ramseyCells21Part18 = true := by decide +kernel

private def ramseyCells21Part19 : List (RamseyCell 21) := [
  ⟨(41/6), [(⟨10, by decide⟩,3), (⟨4, by decide⟩,1), (⟨7, by decide⟩,2), (⟨12, by decide⟩,4), (⟨20, by decide⟩,8), (⟨3, by decide⟩,1), (⟨14, by decide⟩,5), (⟨18, by decide⟩,7), (⟨16, by decide⟩,6), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨5, by decide⟩,2), (⟨8, by decide⟩,3), (⟨13, by decide⟩,5), (⟨1, by decide⟩,1), (⟨19, by decide⟩,8), (⟨15, by decide⟩,6), (⟨17, by decide⟩,7)]⟩,
  ⟨(69/10), [(⟨10, by decide⟩,3), (⟨4, by decide⟩,1), (⟨7, by decide⟩,2), (⟨12, by decide⟩,4), (⟨20, by decide⟩,8), (⟨3, by decide⟩,1), (⟨14, by decide⟩,5), (⟨18, by decide⟩,7), (⟨16, by decide⟩,6), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨5, by decide⟩,2), (⟨8, by decide⟩,3), (⟨13, by decide⟩,5), (⟨19, by decide⟩,8), (⟨1, by decide⟩,1), (⟨15, by decide⟩,6), (⟨17, by decide⟩,7)]⟩,
  ⟨(243/35), [(⟨4, by decide⟩,1), (⟨7, by decide⟩,2), (⟨20, by decide⟩,8), (⟨12, by decide⟩,4), (⟨18, by decide⟩,7), (⟨14, by decide⟩,5), (⟨3, by decide⟩,1), (⟨16, by decide⟩,6), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨5, by decide⟩,2), (⟨19, by decide⟩,8), (⟨13, by decide⟩,5), (⟨8, by decide⟩,3), (⟨1, by decide⟩,1), (⟨17, by decide⟩,7), (⟨15, by decide⟩,6), (⟨10, by decide⟩,4)]⟩,
  ⟨(279/40), [(⟨4, by decide⟩,1), (⟨7, by decide⟩,2), (⟨20, by decide⟩,8), (⟨12, by decide⟩,4), (⟨18, by decide⟩,7), (⟨14, by decide⟩,5), (⟨3, by decide⟩,1), (⟨16, by decide⟩,6), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨19, by decide⟩,8), (⟨5, by decide⟩,2), (⟨13, by decide⟩,5), (⟨8, by decide⟩,3), (⟨1, by decide⟩,1), (⟨17, by decide⟩,7), (⟨15, by decide⟩,6), (⟨10, by decide⟩,4)]⟩,
  ⟨(489/70), [(⟨4, by decide⟩,1), (⟨7, by decide⟩,2), (⟨20, by decide⟩,8), (⟨12, by decide⟩,4), (⟨18, by decide⟩,7), (⟨14, by decide⟩,5), (⟨3, by decide⟩,1), (⟨16, by decide⟩,6), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨19, by decide⟩,8), (⟨13, by decide⟩,5), (⟨5, by decide⟩,2), (⟨8, by decide⟩,3), (⟨17, by decide⟩,7), (⟨1, by decide⟩,1), (⟨15, by decide⟩,6), (⟨10, by decide⟩,4)]⟩,
  ⟨(909/130), [(⟨4, by decide⟩,1), (⟨7, by decide⟩,2), (⟨20, by decide⟩,8), (⟨12, by decide⟩,4), (⟨18, by decide⟩,7), (⟨14, by decide⟩,5), (⟨3, by decide⟩,1), (⟨16, by decide⟩,6), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨19, by decide⟩,8), (⟨13, by decide⟩,5), (⟨5, by decide⟩,2), (⟨8, by decide⟩,3), (⟨17, by decide⟩,7), (⟨15, by decide⟩,6), (⟨1, by decide⟩,1), (⟨10, by decide⟩,4)]⟩,
  ⟨(141/20), [(⟨4, by decide⟩,1), (⟨7, by decide⟩,2), (⟨20, by decide⟩,8), (⟨12, by decide⟩,4), (⟨18, by decide⟩,7), (⟨14, by decide⟩,5), (⟨16, by decide⟩,6), (⟨3, by decide⟩,1), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨19, by decide⟩,8), (⟨13, by decide⟩,5), (⟨5, by decide⟩,2), (⟨8, by decide⟩,3), (⟨17, by decide⟩,7), (⟨15, by decide⟩,6), (⟨1, by decide⟩,1), (⟨10, by decide⟩,4)]⟩,
  ⟨(71/10), [(⟨7, by decide⟩,2), (⟨20, by decide⟩,8), (⟨12, by decide⟩,4), (⟨18, by decide⟩,7), (⟨14, by decide⟩,5), (⟨16, by decide⟩,6), (⟨3, by decide⟩,1), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨19, by decide⟩,8), (⟨13, by decide⟩,5), (⟨5, by decide⟩,2), (⟨8, by decide⟩,3), (⟨17, by decide⟩,7), (⟨15, by decide⟩,6), (⟨1, by decide⟩,1), (⟨10, by decide⟩,4), (⟨4, by decide⟩,2)]⟩,
  ⟨(927/130), [(⟨7, by decide⟩,2), (⟨20, by decide⟩,8), (⟨12, by decide⟩,4), (⟨18, by decide⟩,7), (⟨14, by decide⟩,5), (⟨16, by decide⟩,6), (⟨3, by decide⟩,1), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨2, by decide⟩,1), (⟨19, by decide⟩,8), (⟨13, by decide⟩,5), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨17, by decide⟩,7), (⟨15, by decide⟩,6), (⟨1, by decide⟩,1), (⟨10, by decide⟩,4), (⟨4, by decide⟩,2)]⟩,
  ⟨(143/20), [(⟨20, by decide⟩,8), (⟨7, by decide⟩,2), (⟨12, by decide⟩,4), (⟨18, by decide⟩,7), (⟨14, by decide⟩,5), (⟨16, by decide⟩,6), (⟨3, by decide⟩,1), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨2, by decide⟩,1), (⟨19, by decide⟩,8), (⟨13, by decide⟩,5), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨17, by decide⟩,7), (⟨15, by decide⟩,6), (⟨1, by decide⟩,1), (⟨10, by decide⟩,4), (⟨4, by decide⟩,2)]⟩
]
private theorem ramseyCells21Part19_checked :
    ramseyCellCheck 33 (3/10) (45/7) (143/20) (⟨0, by decide⟩ : Fin 21) (34/5)
      ramseyCells21Part19 = true := by decide +kernel

private def ramseyCells21Part20 : List (RamseyCell 21) := [
  ⟨(43/6), [(⟨20, by decide⟩,8), (⟨7, by decide⟩,2), (⟨12, by decide⟩,4), (⟨18, by decide⟩,7), (⟨14, by decide⟩,5), (⟨16, by decide⟩,6), (⟨3, by decide⟩,1), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨2, by decide⟩,1), (⟨19, by decide⟩,8), (⟨13, by decide⟩,5), (⟨8, by decide⟩,3), (⟨17, by decide⟩,7), (⟨5, by decide⟩,2), (⟨15, by decide⟩,6), (⟨1, by decide⟩,1), (⟨10, by decide⟩,4), (⟨4, by decide⟩,2)]⟩,
  ⟨(36/5), [(⟨20, by decide⟩,8), (⟨7, by decide⟩,2), (⟨12, by decide⟩,4), (⟨18, by decide⟩,7), (⟨14, by decide⟩,5), (⟨16, by decide⟩,6), (⟨3, by decide⟩,1), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨2, by decide⟩,1), (⟨19, by decide⟩,8), (⟨13, by decide⟩,5), (⟨17, by decide⟩,7), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨15, by decide⟩,6), (⟨1, by decide⟩,1), (⟨10, by decide⟩,4), (⟨4, by decide⟩,2)]⟩,
  ⟨(579/80), [(⟨7, by decide⟩,2), (⟨12, by decide⟩,4), (⟨18, by decide⟩,7), (⟨14, by decide⟩,5), (⟨16, by decide⟩,6), (⟨3, by decide⟩,1), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨2, by decide⟩,1), (⟨19, by decide⟩,8), (⟨13, by decide⟩,5), (⟨17, by decide⟩,7), (⟨8, by decide⟩,3), (⟨15, by decide⟩,6), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨10, by decide⟩,4), (⟨4, by decide⟩,2), (⟨20, by decide⟩,9)]⟩,
  ⟨(507/70), [(⟨7, by decide⟩,2), (⟨12, by decide⟩,4), (⟨18, by decide⟩,7), (⟨14, by decide⟩,5), (⟨16, by decide⟩,6), (⟨3, by decide⟩,1), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨2, by decide⟩,1), (⟨19, by decide⟩,8), (⟨13, by decide⟩,5), (⟨17, by decide⟩,7), (⟨8, by decide⟩,3), (⟨15, by decide⟩,6), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨10, by decide⟩,4), (⟨20, by decide⟩,9), (⟨4, by decide⟩,2)]⟩,
  ⟨(1239/170), [(⟨7, by decide⟩,2), (⟨12, by decide⟩,4), (⟨18, by decide⟩,7), (⟨14, by decide⟩,5), (⟨16, by decide⟩,6), (⟨3, by decide⟩,1), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨2, by decide⟩,1), (⟨19, by decide⟩,8), (⟨13, by decide⟩,5), (⟨17, by decide⟩,7), (⟨15, by decide⟩,6), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨10, by decide⟩,4), (⟨20, by decide⟩,9), (⟨4, by decide⟩,2)]⟩,
  ⟨(513/70), [(⟨7, by decide⟩,2), (⟨12, by decide⟩,4), (⟨18, by decide⟩,7), (⟨14, by decide⟩,5), (⟨16, by decide⟩,6), (⟨3, by decide⟩,1), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨19, by decide⟩,8), (⟨2, by decide⟩,1), (⟨13, by decide⟩,5), (⟨17, by decide⟩,7), (⟨15, by decide⟩,6), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨10, by decide⟩,4), (⟨20, by decide⟩,9), (⟨4, by decide⟩,2)]⟩,
  ⟨(37/5), [(⟨12, by decide⟩,4), (⟨18, by decide⟩,7), (⟨14, by decide⟩,5), (⟨16, by decide⟩,6), (⟨3, by decide⟩,1), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨19, by decide⟩,8), (⟨2, by decide⟩,1), (⟨13, by decide⟩,5), (⟨17, by decide⟩,7), (⟨15, by decide⟩,6), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨10, by decide⟩,4), (⟨20, by decide⟩,9), (⟨4, by decide⟩,2), (⟨7, by decide⟩,3)]⟩,
  ⟨(223/30), [(⟨18, by decide⟩,7), (⟨14, by decide⟩,5), (⟨16, by decide⟩,6), (⟨9, by decide⟩,3), (⟨3, by decide⟩,1), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨19, by decide⟩,8), (⟨2, by decide⟩,1), (⟨13, by decide⟩,5), (⟨17, by decide⟩,7), (⟨15, by decide⟩,6), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨10, by decide⟩,4), (⟨20, by decide⟩,9), (⟨4, by decide⟩,2), (⟨7, by decide⟩,3), (⟨12, by decide⟩,5)]⟩,
  ⟨(15/2), [(⟨14, by decide⟩,5), (⟨16, by decide⟩,6), (⟨9, by decide⟩,3), (⟨3, by decide⟩,1), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨19, by decide⟩,8), (⟨2, by decide⟩,1), (⟨13, by decide⟩,5), (⟨17, by decide⟩,7), (⟨15, by decide⟩,6), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨10, by decide⟩,4), (⟨20, by decide⟩,9), (⟨4, by decide⟩,2), (⟨7, by decide⟩,3), (⟨12, by decide⟩,5), (⟨18, by decide⟩,8)]⟩,
  ⟨(264/35), [(⟨16, by decide⟩,6), (⟨14, by decide⟩,5), (⟨9, by decide⟩,3), (⟨3, by decide⟩,1), (⟨6, by decide⟩,2), (⟨19, by decide⟩,8), (⟨11, by decide⟩,4), (⟨17, by decide⟩,7), (⟨13, by decide⟩,5), (⟨2, by decide⟩,1), (⟨15, by decide⟩,6), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨20, by decide⟩,9), (⟨10, by decide⟩,4), (⟨4, by decide⟩,2), (⟨18, by decide⟩,8), (⟨12, by decide⟩,5), (⟨7, by decide⟩,3)]⟩
]
private theorem ramseyCells21Part20_checked :
    ramseyCellCheck 33 (3/10) (45/7) (264/35) (⟨0, by decide⟩ : Fin 21) (143/20)
      ramseyCells21Part20 = true := by decide +kernel

private def ramseyCells21Part21 : List (RamseyCell 21) := [
  ⟨(303/40), [(⟨16, by decide⟩,6), (⟨14, by decide⟩,5), (⟨9, by decide⟩,3), (⟨3, by decide⟩,1), (⟨6, by decide⟩,2), (⟨19, by decide⟩,8), (⟨11, by decide⟩,4), (⟨17, by decide⟩,7), (⟨13, by decide⟩,5), (⟨2, by decide⟩,1), (⟨15, by decide⟩,6), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨20, by decide⟩,9), (⟨10, by decide⟩,4), (⟨18, by decide⟩,8), (⟨4, by decide⟩,2), (⟨12, by decide⟩,5), (⟨7, by decide⟩,3)]⟩,
  ⟨(531/70), [(⟨14, by decide⟩,5), (⟨9, by decide⟩,3), (⟨3, by decide⟩,1), (⟨6, by decide⟩,2), (⟨19, by decide⟩,8), (⟨11, by decide⟩,4), (⟨17, by decide⟩,7), (⟨13, by decide⟩,5), (⟨2, by decide⟩,1), (⟨15, by decide⟩,6), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨20, by decide⟩,9), (⟨10, by decide⟩,4), (⟨18, by decide⟩,8), (⟨12, by decide⟩,5), (⟨4, by decide⟩,2), (⟨7, by decide⟩,3), (⟨16, by decide⟩,7)]⟩,
  ⟨(987/130), [(⟨9, by decide⟩,3), (⟨3, by decide⟩,1), (⟨6, by decide⟩,2), (⟨19, by decide⟩,8), (⟨11, by decide⟩,4), (⟨17, by decide⟩,7), (⟨13, by decide⟩,5), (⟨2, by decide⟩,1), (⟨15, by decide⟩,6), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨20, by decide⟩,9), (⟨10, by decide⟩,4), (⟨18, by decide⟩,8), (⟨12, by decide⟩,5), (⟨4, by decide⟩,2), (⟨7, by decide⟩,3), (⟨16, by decide⟩,7), (⟨14, by decide⟩,6)]⟩,
  ⟨(1443/190), [(⟨9, by decide⟩,3), (⟨3, by decide⟩,1), (⟨6, by decide⟩,2), (⟨19, by decide⟩,8), (⟨11, by decide⟩,4), (⟨17, by decide⟩,7), (⟨13, by decide⟩,5), (⟨15, by decide⟩,6), (⟨2, by decide⟩,1), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨20, by decide⟩,9), (⟨10, by decide⟩,4), (⟨18, by decide⟩,8), (⟨12, by decide⟩,5), (⟨4, by decide⟩,2), (⟨7, by decide⟩,3), (⟨16, by decide⟩,7), (⟨14, by decide⟩,6)]⟩,
  ⟨(77/10), [(⟨9, by decide⟩,3), (⟨3, by decide⟩,1), (⟨6, by decide⟩,2), (⟨19, by decide⟩,8), (⟨11, by decide⟩,4), (⟨17, by decide⟩,7), (⟨13, by decide⟩,5), (⟨15, by decide⟩,6), (⟨2, by decide⟩,1), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨20, by decide⟩,9), (⟨1, by decide⟩,1), (⟨10, by decide⟩,4), (⟨18, by decide⟩,8), (⟨12, by decide⟩,5), (⟨4, by decide⟩,2), (⟨7, by decide⟩,3), (⟨16, by decide⟩,7), (⟨14, by decide⟩,6)]⟩,
  ⟨(201/26), [(⟨9, by decide⟩,3), (⟨3, by decide⟩,1), (⟨6, by decide⟩,2), (⟨19, by decide⟩,8), (⟨11, by decide⟩,4), (⟨17, by decide⟩,7), (⟨13, by decide⟩,5), (⟨15, by decide⟩,6), (⟨2, by decide⟩,1), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨20, by decide⟩,9), (⟨10, by decide⟩,4), (⟨1, by decide⟩,1), (⟨18, by decide⟩,8), (⟨12, by decide⟩,5), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2), (⟨16, by decide⟩,7), (⟨14, by decide⟩,6)]⟩,
  ⟨(31/4), [(⟨9, by decide⟩,3), (⟨3, by decide⟩,1), (⟨19, by decide⟩,8), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨17, by decide⟩,7), (⟨13, by decide⟩,5), (⟨15, by decide⟩,6), (⟨2, by decide⟩,1), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨20, by decide⟩,9), (⟨10, by decide⟩,4), (⟨1, by decide⟩,1), (⟨18, by decide⟩,8), (⟨12, by decide⟩,5), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2), (⟨16, by decide⟩,7), (⟨14, by decide⟩,6)]⟩,
  ⟨(233/30), [(⟨9, by decide⟩,3), (⟨3, by decide⟩,1), (⟨19, by decide⟩,8), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨17, by decide⟩,7), (⟨13, by decide⟩,5), (⟨15, by decide⟩,6), (⟨2, by decide⟩,1), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨20, by decide⟩,9), (⟨10, by decide⟩,4), (⟨1, by decide⟩,1), (⟨18, by decide⟩,8), (⟨12, by decide⟩,5), (⟨7, by decide⟩,3), (⟨16, by decide⟩,7), (⟨4, by decide⟩,2), (⟨14, by decide⟩,6)]⟩,
  ⟨(39/5), [(⟨9, by decide⟩,3), (⟨3, by decide⟩,1), (⟨19, by decide⟩,8), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨17, by decide⟩,7), (⟨13, by decide⟩,5), (⟨15, by decide⟩,6), (⟨2, by decide⟩,1), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨20, by decide⟩,9), (⟨10, by decide⟩,4), (⟨1, by decide⟩,1), (⟨18, by decide⟩,8), (⟨12, by decide⟩,5), (⟨16, by decide⟩,7), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2), (⟨14, by decide⟩,6)]⟩,
  ⟨(627/80), [(⟨9, by decide⟩,3), (⟨3, by decide⟩,1), (⟨19, by decide⟩,8), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨17, by decide⟩,7), (⟨13, by decide⟩,5), (⟨15, by decide⟩,6), (⟨2, by decide⟩,1), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨20, by decide⟩,9), (⟨10, by decide⟩,4), (⟨1, by decide⟩,1), (⟨18, by decide⟩,8), (⟨12, by decide⟩,5), (⟨16, by decide⟩,7), (⟨7, by decide⟩,3), (⟨14, by decide⟩,6), (⟨4, by decide⟩,2)]⟩
]
private theorem ramseyCells21Part21_checked :
    ramseyCellCheck 33 (3/10) (45/7) (627/80) (⟨0, by decide⟩ : Fin 21) (264/35)
      ramseyCells21Part21 = true := by decide +kernel

private def ramseyCells21Part22 : List (RamseyCell 21) := [
  ⟨(549/70), [(⟨9, by decide⟩,3), (⟨19, by decide⟩,8), (⟨3, by decide⟩,1), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨17, by decide⟩,7), (⟨13, by decide⟩,5), (⟨15, by decide⟩,6), (⟨2, by decide⟩,1), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨20, by decide⟩,9), (⟨10, by decide⟩,4), (⟨1, by decide⟩,1), (⟨18, by decide⟩,8), (⟨12, by decide⟩,5), (⟨16, by decide⟩,7), (⟨7, by decide⟩,3), (⟨14, by decide⟩,6), (⟨4, by decide⟩,2)]⟩,
  ⟨(1341/170), [(⟨9, by decide⟩,3), (⟨19, by decide⟩,8), (⟨3, by decide⟩,1), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨17, by decide⟩,7), (⟨13, by decide⟩,5), (⟨15, by decide⟩,6), (⟨2, by decide⟩,1), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨20, by decide⟩,9), (⟨10, by decide⟩,4), (⟨1, by decide⟩,1), (⟨18, by decide⟩,8), (⟨12, by decide⟩,5), (⟨16, by decide⟩,7), (⟨14, by decide⟩,6), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2)]⟩,
  ⟨(79/10), [(⟨9, by decide⟩,3), (⟨19, by decide⟩,8), (⟨3, by decide⟩,1), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨17, by decide⟩,7), (⟨13, by decide⟩,5), (⟨15, by decide⟩,6), (⟨2, by decide⟩,1), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨20, by decide⟩,9), (⟨10, by decide⟩,4), (⟨18, by decide⟩,8), (⟨1, by decide⟩,1), (⟨12, by decide⟩,5), (⟨16, by decide⟩,7), (⟨14, by decide⟩,6), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2)]⟩,
  ⟨8, [(⟨9, by decide⟩,3), (⟨19, by decide⟩,8), (⟨3, by decide⟩,1), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨17, by decide⟩,7), (⟨13, by decide⟩,5), (⟨15, by decide⟩,6), (⟨2, by decide⟩,1), (⟨8, by decide⟩,3), (⟨20, by decide⟩,9), (⟨5, by decide⟩,2), (⟨10, by decide⟩,4), (⟨18, by decide⟩,8), (⟨1, by decide⟩,1), (⟨12, by decide⟩,5), (⟨16, by decide⟩,7), (⟨14, by decide⟩,6), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2)]⟩,
  ⟨(121/15), [(⟨9, by decide⟩,3), (⟨19, by decide⟩,8), (⟨3, by decide⟩,1), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨17, by decide⟩,7), (⟨13, by decide⟩,5), (⟨15, by decide⟩,6), (⟨8, by decide⟩,3), (⟨2, by decide⟩,1), (⟨20, by decide⟩,9), (⟨5, by decide⟩,2), (⟨10, by decide⟩,4), (⟨18, by decide⟩,8), (⟨1, by decide⟩,1), (⟨12, by decide⟩,5), (⟨16, by decide⟩,7), (⟨14, by decide⟩,6), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2)]⟩,
  ⟨(81/10), [(⟨9, by decide⟩,3), (⟨19, by decide⟩,8), (⟨3, by decide⟩,1), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨17, by decide⟩,7), (⟨13, by decide⟩,5), (⟨15, by decide⟩,6), (⟨8, by decide⟩,3), (⟨20, by decide⟩,9), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨10, by decide⟩,4), (⟨18, by decide⟩,8), (⟨1, by decide⟩,1), (⟨12, by decide⟩,5), (⟨16, by decide⟩,7), (⟨14, by decide⟩,6), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2)]⟩,
  ⟨(57/7), [(⟨19, by decide⟩,8), (⟨9, by decide⟩,3), (⟨3, by decide⟩,1), (⟨17, by decide⟩,7), (⟨11, by decide⟩,4), (⟨6, by decide⟩,2), (⟨15, by decide⟩,6), (⟨13, by decide⟩,5), (⟨20, by decide⟩,9), (⟨8, by decide⟩,3), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨18, by decide⟩,8), (⟨10, by decide⟩,4), (⟨16, by decide⟩,7), (⟨12, by decide⟩,5), (⟨1, by decide⟩,1), (⟨14, by decide⟩,6), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2)]⟩,
  ⟨(327/40), [(⟨19, by decide⟩,8), (⟨9, by decide⟩,3), (⟨17, by decide⟩,7), (⟨3, by decide⟩,1), (⟨11, by decide⟩,4), (⟨6, by decide⟩,2), (⟨15, by decide⟩,6), (⟨13, by decide⟩,5), (⟨20, by decide⟩,9), (⟨8, by decide⟩,3), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨18, by decide⟩,8), (⟨10, by decide⟩,4), (⟨16, by decide⟩,7), (⟨12, by decide⟩,5), (⟨1, by decide⟩,1), (⟨14, by decide⟩,6), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2)]⟩,
  ⟨(213/26), [(⟨19, by decide⟩,8), (⟨9, by decide⟩,3), (⟨17, by decide⟩,7), (⟨11, by decide⟩,4), (⟨3, by decide⟩,1), (⟨6, by decide⟩,2), (⟨15, by decide⟩,6), (⟨13, by decide⟩,5), (⟨20, by decide⟩,9), (⟨8, by decide⟩,3), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨18, by decide⟩,8), (⟨10, by decide⟩,4), (⟨16, by decide⟩,7), (⟨12, by decide⟩,5), (⟨1, by decide⟩,1), (⟨14, by decide⟩,6), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2)]⟩,
  ⟨(1557/190), [(⟨19, by decide⟩,8), (⟨9, by decide⟩,3), (⟨17, by decide⟩,7), (⟨11, by decide⟩,4), (⟨3, by decide⟩,1), (⟨6, by decide⟩,2), (⟨15, by decide⟩,6), (⟨13, by decide⟩,5), (⟨20, by decide⟩,9), (⟨8, by decide⟩,3), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨18, by decide⟩,8), (⟨10, by decide⟩,4), (⟨16, by decide⟩,7), (⟨12, by decide⟩,5), (⟨14, by decide⟩,6), (⟨1, by decide⟩,1), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2)]⟩
]
private theorem ramseyCells21Part22_checked :
    ramseyCellCheck 33 (3/10) (45/7) (1557/190) (⟨0, by decide⟩ : Fin 21) (627/80)
      ramseyCells21Part22 = true := by decide +kernel

private def ramseyCells21Part23 : List (RamseyCell 21) := [
  ⟨(83/10), [(⟨9, by decide⟩,3), (⟨17, by decide⟩,7), (⟨11, by decide⟩,4), (⟨3, by decide⟩,1), (⟨6, by decide⟩,2), (⟨15, by decide⟩,6), (⟨13, by decide⟩,5), (⟨20, by decide⟩,9), (⟨8, by decide⟩,3), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨18, by decide⟩,8), (⟨10, by decide⟩,4), (⟨16, by decide⟩,7), (⟨12, by decide⟩,5), (⟨14, by decide⟩,6), (⟨1, by decide⟩,1), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2), (⟨19, by decide⟩,9)]⟩,
  ⟨(1083/130), [(⟨17, by decide⟩,7), (⟨11, by decide⟩,4), (⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨15, by decide⟩,6), (⟨13, by decide⟩,5), (⟨20, by decide⟩,9), (⟨8, by decide⟩,3), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨18, by decide⟩,8), (⟨10, by decide⟩,4), (⟨16, by decide⟩,7), (⟨12, by decide⟩,5), (⟨14, by decide⟩,6), (⟨1, by decide⟩,1), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2), (⟨19, by decide⟩,9), (⟨9, by decide⟩,4)]⟩,
  ⟨(167/20), [(⟨17, by decide⟩,7), (⟨11, by decide⟩,4), (⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨15, by decide⟩,6), (⟨13, by decide⟩,5), (⟨20, by decide⟩,9), (⟨8, by decide⟩,3), (⟨2, by decide⟩,1), (⟨18, by decide⟩,8), (⟨5, by decide⟩,2), (⟨10, by decide⟩,4), (⟨16, by decide⟩,7), (⟨12, by decide⟩,5), (⟨14, by decide⟩,6), (⟨1, by decide⟩,1), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2), (⟨19, by decide⟩,9), (⟨9, by decide⟩,4)]⟩,
  ⟨(251/30), [(⟨17, by decide⟩,7), (⟨11, by decide⟩,4), (⟨6, by decide⟩,2), (⟨15, by decide⟩,6), (⟨3, by decide⟩,1), (⟨13, by decide⟩,5), (⟨20, by decide⟩,9), (⟨8, by decide⟩,3), (⟨2, by decide⟩,1), (⟨18, by decide⟩,8), (⟨5, by decide⟩,2), (⟨10, by decide⟩,4), (⟨16, by decide⟩,7), (⟨12, by decide⟩,5), (⟨14, by decide⟩,6), (⟨1, by decide⟩,1), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2), (⟨19, by decide⟩,9), (⟨9, by decide⟩,4)]⟩,
  ⟨(42/5), [(⟨17, by decide⟩,7), (⟨11, by decide⟩,4), (⟨15, by decide⟩,6), (⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨13, by decide⟩,5), (⟨20, by decide⟩,9), (⟨8, by decide⟩,3), (⟨2, by decide⟩,1), (⟨18, by decide⟩,8), (⟨5, by decide⟩,2), (⟨10, by decide⟩,4), (⟨16, by decide⟩,7), (⟨12, by decide⟩,5), (⟨14, by decide⟩,6), (⟨1, by decide⟩,1), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2), (⟨19, by decide⟩,9), (⟨9, by decide⟩,4)]⟩,
  ⟨(135/16), [(⟨17, by decide⟩,7), (⟨11, by decide⟩,4), (⟨15, by decide⟩,6), (⟨6, by decide⟩,2), (⟨13, by decide⟩,5), (⟨3, by decide⟩,1), (⟨20, by decide⟩,9), (⟨8, by decide⟩,3), (⟨2, by decide⟩,1), (⟨18, by decide⟩,8), (⟨5, by decide⟩,2), (⟨10, by decide⟩,4), (⟨16, by decide⟩,7), (⟨12, by decide⟩,5), (⟨14, by decide⟩,6), (⟨1, by decide⟩,1), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2), (⟨19, by decide⟩,9), (⟨9, by decide⟩,4)]⟩,
  ⟨(591/70), [(⟨17, by decide⟩,7), (⟨11, by decide⟩,4), (⟨15, by decide⟩,6), (⟨6, by decide⟩,2), (⟨13, by decide⟩,5), (⟨3, by decide⟩,1), (⟨20, by decide⟩,9), (⟨8, by decide⟩,3), (⟨18, by decide⟩,8), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨10, by decide⟩,4), (⟨16, by decide⟩,7), (⟨12, by decide⟩,5), (⟨14, by decide⟩,6), (⟨1, by decide⟩,1), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2), (⟨19, by decide⟩,9), (⟨9, by decide⟩,4)]⟩,
  ⟨(1443/170), [(⟨17, by decide⟩,7), (⟨11, by decide⟩,4), (⟨15, by decide⟩,6), (⟨13, by decide⟩,5), (⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨20, by decide⟩,9), (⟨8, by decide⟩,3), (⟨18, by decide⟩,8), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨10, by decide⟩,4), (⟨16, by decide⟩,7), (⟨12, by decide⟩,5), (⟨14, by decide⟩,6), (⟨1, by decide⟩,1), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2), (⟨19, by decide⟩,9), (⟨9, by decide⟩,4)]⟩,
  ⟨(17/2), [(⟨11, by decide⟩,4), (⟨15, by decide⟩,6), (⟨13, by decide⟩,5), (⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨20, by decide⟩,9), (⟨8, by decide⟩,3), (⟨18, by decide⟩,8), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨10, by decide⟩,4), (⟨16, by decide⟩,7), (⟨12, by decide⟩,5), (⟨14, by decide⟩,6), (⟨1, by decide⟩,1), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2), (⟨19, by decide⟩,9), (⟨9, by decide⟩,4), (⟨17, by decide⟩,8)]⟩,
  ⟨(43/5), [(⟨11, by decide⟩,4), (⟨15, by decide⟩,6), (⟨13, by decide⟩,5), (⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨20, by decide⟩,9), (⟨8, by decide⟩,3), (⟨18, by decide⟩,8), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨10, by decide⟩,4), (⟨16, by decide⟩,7), (⟨12, by decide⟩,5), (⟨14, by decide⟩,6), (⟨1, by decide⟩,1), (⟨7, by decide⟩,3), (⟨19, by decide⟩,9), (⟨4, by decide⟩,2), (⟨9, by decide⟩,4), (⟨17, by decide⟩,8)]⟩
]
private theorem ramseyCells21Part23_checked :
    ramseyCellCheck 33 (3/10) (45/7) (43/5) (⟨0, by decide⟩ : Fin 21) (1557/190)
      ramseyCells21Part23 = true := by decide +kernel

private def ramseyCells21Part24 : List (RamseyCell 21) := [
  ⟨(1467/170), [(⟨11, by decide⟩,4), (⟨15, by decide⟩,6), (⟨13, by decide⟩,5), (⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨20, by decide⟩,9), (⟨8, by decide⟩,3), (⟨18, by decide⟩,8), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨10, by decide⟩,4), (⟨16, by decide⟩,7), (⟨12, by decide⟩,5), (⟨14, by decide⟩,6), (⟨7, by decide⟩,3), (⟨1, by decide⟩,1), (⟨19, by decide⟩,9), (⟨4, by decide⟩,2), (⟨9, by decide⟩,4), (⟨17, by decide⟩,8)]⟩,
  ⟨(26/3), [(⟨11, by decide⟩,4), (⟨15, by decide⟩,6), (⟨13, by decide⟩,5), (⟨6, by decide⟩,2), (⟨20, by decide⟩,9), (⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨18, by decide⟩,8), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨10, by decide⟩,4), (⟨16, by decide⟩,7), (⟨12, by decide⟩,5), (⟨14, by decide⟩,6), (⟨7, by decide⟩,3), (⟨1, by decide⟩,1), (⟨19, by decide⟩,9), (⟨4, by decide⟩,2), (⟨9, by decide⟩,4), (⟨17, by decide⟩,8)]⟩,
  ⟨(87/10), [(⟨11, by decide⟩,4), (⟨15, by decide⟩,6), (⟨13, by decide⟩,5), (⟨6, by decide⟩,2), (⟨20, by decide⟩,9), (⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨18, by decide⟩,8), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨10, by decide⟩,4), (⟨16, by decide⟩,7), (⟨12, by decide⟩,5), (⟨14, by decide⟩,6), (⟨7, by decide⟩,3), (⟨19, by decide⟩,9), (⟨1, by decide⟩,1), (⟨4, by decide⟩,2), (⟨9, by decide⟩,4), (⟨17, by decide⟩,8)]⟩,
  ⟨(306/35), [(⟨13, by decide⟩,5), (⟨20, by decide⟩,9), (⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,8), (⟨8, by decide⟩,3), (⟨2, by decide⟩,1), (⟨16, by decide⟩,7), (⟨10, by decide⟩,4), (⟨5, by decide⟩,2), (⟨14, by decide⟩,6), (⟨12, by decide⟩,5), (⟨19, by decide⟩,9), (⟨7, by decide⟩,3), (⟨1, by decide⟩,1), (⟨4, by decide⟩,2), (⟨17, by decide⟩,8), (⟨9, by decide⟩,4), (⟨15, by decide⟩,7), (⟨11, by decide⟩,5)]⟩,
  ⟨(351/40), [(⟨13, by decide⟩,5), (⟨20, by decide⟩,9), (⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,8), (⟨8, by decide⟩,3), (⟨16, by decide⟩,7), (⟨2, by decide⟩,1), (⟨10, by decide⟩,4), (⟨5, by decide⟩,2), (⟨14, by decide⟩,6), (⟨12, by decide⟩,5), (⟨19, by decide⟩,9), (⟨7, by decide⟩,3), (⟨1, by decide⟩,1), (⟨4, by decide⟩,2), (⟨17, by decide⟩,8), (⟨9, by decide⟩,4), (⟨15, by decide⟩,7), (⟨11, by decide⟩,5)]⟩,
  ⟨(1143/130), [(⟨13, by decide⟩,5), (⟨20, by decide⟩,9), (⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,8), (⟨8, by decide⟩,3), (⟨16, by decide⟩,7), (⟨10, by decide⟩,4), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨14, by decide⟩,6), (⟨12, by decide⟩,5), (⟨19, by decide⟩,9), (⟨7, by decide⟩,3), (⟨1, by decide⟩,1), (⟨4, by decide⟩,2), (⟨17, by decide⟩,8), (⟨9, by decide⟩,4), (⟨15, by decide⟩,7), (⟨11, by decide⟩,5)]⟩,
  ⟨(177/20), [(⟨20, by decide⟩,9), (⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,8), (⟨8, by decide⟩,3), (⟨16, by decide⟩,7), (⟨10, by decide⟩,4), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨14, by decide⟩,6), (⟨12, by decide⟩,5), (⟨19, by decide⟩,9), (⟨7, by decide⟩,3), (⟨1, by decide⟩,1), (⟨4, by decide⟩,2), (⟨17, by decide⟩,8), (⟨9, by decide⟩,4), (⟨15, by decide⟩,7), (⟨11, by decide⟩,5), (⟨13, by decide⟩,6)]⟩,
  ⟨(89/10), [(⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,8), (⟨8, by decide⟩,3), (⟨16, by decide⟩,7), (⟨10, by decide⟩,4), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨14, by decide⟩,6), (⟨12, by decide⟩,5), (⟨19, by decide⟩,9), (⟨7, by decide⟩,3), (⟨1, by decide⟩,1), (⟨4, by decide⟩,2), (⟨17, by decide⟩,8), (⟨9, by decide⟩,4), (⟨15, by decide⟩,7), (⟨11, by decide⟩,5), (⟨13, by decide⟩,6), (⟨20, by decide⟩,10)]⟩,
  ⟨(1161/130), [(⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,8), (⟨8, by decide⟩,3), (⟨16, by decide⟩,7), (⟨10, by decide⟩,4), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨14, by decide⟩,6), (⟨12, by decide⟩,5), (⟨19, by decide⟩,9), (⟨7, by decide⟩,3), (⟨1, by decide⟩,1), (⟨4, by decide⟩,2), (⟨17, by decide⟩,8), (⟨9, by decide⟩,4), (⟨15, by decide⟩,7), (⟨11, by decide⟩,5), (⟨13, by decide⟩,6), (⟨20, by decide⟩,10)]⟩,
  ⟨(179/20), [(⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,8), (⟨8, by decide⟩,3), (⟨16, by decide⟩,7), (⟨10, by decide⟩,4), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨14, by decide⟩,6), (⟨12, by decide⟩,5), (⟨19, by decide⟩,9), (⟨7, by decide⟩,3), (⟨1, by decide⟩,1), (⟨17, by decide⟩,8), (⟨4, by decide⟩,2), (⟨9, by decide⟩,4), (⟨15, by decide⟩,7), (⟨11, by decide⟩,5), (⟨13, by decide⟩,6), (⟨20, by decide⟩,10)]⟩
]
private theorem ramseyCells21Part24_checked :
    ramseyCellCheck 33 (3/10) (45/7) (179/20) (⟨0, by decide⟩ : Fin 21) (43/5)
      ramseyCells21Part24 = true := by decide +kernel

private def ramseyCells21Part25 : List (RamseyCell 21) := [
  ⟨(627/70), [(⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,8), (⟨8, by decide⟩,3), (⟨16, by decide⟩,7), (⟨10, by decide⟩,4), (⟨5, by decide⟩,2), (⟨14, by decide⟩,6), (⟨2, by decide⟩,1), (⟨12, by decide⟩,5), (⟨19, by decide⟩,9), (⟨7, by decide⟩,3), (⟨1, by decide⟩,1), (⟨17, by decide⟩,8), (⟨4, by decide⟩,2), (⟨9, by decide⟩,4), (⟨15, by decide⟩,7), (⟨11, by decide⟩,5), (⟨13, by decide⟩,6), (⟨20, by decide⟩,10)]⟩,
  ⟨(269/30), [(⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,8), (⟨8, by decide⟩,3), (⟨16, by decide⟩,7), (⟨10, by decide⟩,4), (⟨5, by decide⟩,2), (⟨14, by decide⟩,6), (⟨2, by decide⟩,1), (⟨12, by decide⟩,5), (⟨19, by decide⟩,9), (⟨7, by decide⟩,3), (⟨1, by decide⟩,1), (⟨17, by decide⟩,8), (⟨4, by decide⟩,2), (⟨9, by decide⟩,4), (⟨15, by decide⟩,7), (⟨11, by decide⟩,5), (⟨20, by decide⟩,10), (⟨13, by decide⟩,6)]⟩,
  ⟨9, [(⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,8), (⟨8, by decide⟩,3), (⟨16, by decide⟩,7), (⟨10, by decide⟩,4), (⟨14, by decide⟩,6), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨12, by decide⟩,5), (⟨19, by decide⟩,9), (⟨7, by decide⟩,3), (⟨1, by decide⟩,1), (⟨17, by decide⟩,8), (⟨4, by decide⟩,2), (⟨9, by decide⟩,4), (⟨15, by decide⟩,7), (⟨11, by decide⟩,5), (⟨20, by decide⟩,10), (⟨13, by decide⟩,6)]⟩,
  ⟨(271/30), [(⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,8), (⟨8, by decide⟩,3), (⟨16, by decide⟩,7), (⟨10, by decide⟩,4), (⟨14, by decide⟩,6), (⟨5, by decide⟩,2), (⟨12, by decide⟩,5), (⟨2, by decide⟩,1), (⟨19, by decide⟩,9), (⟨7, by decide⟩,3), (⟨1, by decide⟩,1), (⟨17, by decide⟩,8), (⟨4, by decide⟩,2), (⟨9, by decide⟩,4), (⟨15, by decide⟩,7), (⟨11, by decide⟩,5), (⟨20, by decide⟩,10), (⟨13, by decide⟩,6)]⟩,
  ⟨(723/80), [(⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,8), (⟨8, by decide⟩,3), (⟨16, by decide⟩,7), (⟨10, by decide⟩,4), (⟨14, by decide⟩,6), (⟨5, by decide⟩,2), (⟨12, by decide⟩,5), (⟨2, by decide⟩,1), (⟨19, by decide⟩,9), (⟨7, by decide⟩,3), (⟨1, by decide⟩,1), (⟨17, by decide⟩,8), (⟨4, by decide⟩,2), (⟨9, by decide⟩,4), (⟨15, by decide⟩,7), (⟨20, by decide⟩,10), (⟨11, by decide⟩,5), (⟨13, by decide⟩,6)]⟩,
  ⟨(633/70), [(⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,8), (⟨8, by decide⟩,3), (⟨16, by decide⟩,7), (⟨10, by decide⟩,4), (⟨14, by decide⟩,6), (⟨5, by decide⟩,2), (⟨12, by decide⟩,5), (⟨2, by decide⟩,1), (⟨19, by decide⟩,9), (⟨7, by decide⟩,3), (⟨17, by decide⟩,8), (⟨1, by decide⟩,1), (⟨4, by decide⟩,2), (⟨9, by decide⟩,4), (⟨15, by decide⟩,7), (⟨20, by decide⟩,10), (⟨11, by decide⟩,5), (⟨13, by decide⟩,6)]⟩,
  ⟨(91/10), [(⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,8), (⟨8, by decide⟩,3), (⟨16, by decide⟩,7), (⟨10, by decide⟩,4), (⟨14, by decide⟩,6), (⟨12, by decide⟩,5), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨19, by decide⟩,9), (⟨7, by decide⟩,3), (⟨17, by decide⟩,8), (⟨1, by decide⟩,1), (⟨4, by decide⟩,2), (⟨9, by decide⟩,4), (⟨15, by decide⟩,7), (⟨20, by decide⟩,10), (⟨11, by decide⟩,5), (⟨13, by decide⟩,6)]⟩,
  ⟨(46/5), [(⟨6, by decide⟩,2), (⟨18, by decide⟩,8), (⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨16, by decide⟩,7), (⟨10, by decide⟩,4), (⟨14, by decide⟩,6), (⟨12, by decide⟩,5), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨19, by decide⟩,9), (⟨7, by decide⟩,3), (⟨17, by decide⟩,8), (⟨1, by decide⟩,1), (⟨4, by decide⟩,2), (⟨9, by decide⟩,4), (⟨15, by decide⟩,7), (⟨20, by decide⟩,10), (⟨11, by decide⟩,5), (⟨13, by decide⟩,6)]⟩,
  ⟨(1569/170), [(⟨18, by decide⟩,8), (⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨16, by decide⟩,7), (⟨10, by decide⟩,4), (⟨14, by decide⟩,6), (⟨12, by decide⟩,5), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨19, by decide⟩,9), (⟨7, by decide⟩,3), (⟨17, by decide⟩,8), (⟨1, by decide⟩,1), (⟨4, by decide⟩,2), (⟨9, by decide⟩,4), (⟨15, by decide⟩,7), (⟨20, by decide⟩,10), (⟨11, by decide⟩,5), (⟨13, by decide⟩,6), (⟨6, by decide⟩,3)]⟩,
  ⟨(139/15), [(⟨18, by decide⟩,8), (⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨16, by decide⟩,7), (⟨10, by decide⟩,4), (⟨14, by decide⟩,6), (⟨12, by decide⟩,5), (⟨5, by decide⟩,2), (⟨19, by decide⟩,9), (⟨2, by decide⟩,1), (⟨7, by decide⟩,3), (⟨17, by decide⟩,8), (⟨1, by decide⟩,1), (⟨4, by decide⟩,2), (⟨9, by decide⟩,4), (⟨15, by decide⟩,7), (⟨20, by decide⟩,10), (⟨11, by decide⟩,5), (⟨13, by decide⟩,6), (⟨6, by decide⟩,3)]⟩
]
private theorem ramseyCells21Part25_checked :
    ramseyCellCheck 33 (3/10) (45/7) (139/15) (⟨0, by decide⟩ : Fin 21) (179/20)
      ramseyCells21Part25 = true := by decide +kernel

private def ramseyCells21Part26 : List (RamseyCell 21) := [
  ⟨(93/10), [(⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨16, by decide⟩,7), (⟨10, by decide⟩,4), (⟨14, by decide⟩,6), (⟨12, by decide⟩,5), (⟨5, by decide⟩,2), (⟨19, by decide⟩,9), (⟨2, by decide⟩,1), (⟨7, by decide⟩,3), (⟨17, by decide⟩,8), (⟨1, by decide⟩,1), (⟨4, by decide⟩,2), (⟨9, by decide⟩,4), (⟨15, by decide⟩,7), (⟨20, by decide⟩,10), (⟨11, by decide⟩,5), (⟨13, by decide⟩,6), (⟨6, by decide⟩,3), (⟨18, by decide⟩,9)]⟩,
  ⟨(1773/190), [(⟨3, by decide⟩,1), (⟨16, by decide⟩,7), (⟨8, by decide⟩,3), (⟨14, by decide⟩,6), (⟨10, by decide⟩,4), (⟨12, by decide⟩,5), (⟨19, by decide⟩,9), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,8), (⟨7, by decide⟩,3), (⟨1, by decide⟩,1), (⟨20, by decide⟩,10), (⟨15, by decide⟩,7), (⟨9, by decide⟩,4), (⟨4, by decide⟩,2), (⟨13, by decide⟩,6), (⟨11, by decide⟩,5), (⟨18, by decide⟩,9), (⟨6, by decide⟩,3)]⟩,
  ⟨(327/35), [(⟨3, by decide⟩,1), (⟨16, by decide⟩,7), (⟨8, by decide⟩,3), (⟨14, by decide⟩,6), (⟨10, by decide⟩,4), (⟨12, by decide⟩,5), (⟨19, by decide⟩,9), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,8), (⟨7, by decide⟩,3), (⟨20, by decide⟩,10), (⟨1, by decide⟩,1), (⟨15, by decide⟩,7), (⟨9, by decide⟩,4), (⟨4, by decide⟩,2), (⟨13, by decide⟩,6), (⟨11, by decide⟩,5), (⟨18, by decide⟩,9), (⟨6, by decide⟩,3)]⟩,
  ⟨(75/8), [(⟨3, by decide⟩,1), (⟨16, by decide⟩,7), (⟨8, by decide⟩,3), (⟨14, by decide⟩,6), (⟨10, by decide⟩,4), (⟨12, by decide⟩,5), (⟨19, by decide⟩,9), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,8), (⟨7, by decide⟩,3), (⟨20, by decide⟩,10), (⟨15, by decide⟩,7), (⟨1, by decide⟩,1), (⟨9, by decide⟩,4), (⟨4, by decide⟩,2), (⟨13, by decide⟩,6), (⟨11, by decide⟩,5), (⟨18, by decide⟩,9), (⟨6, by decide⟩,3)]⟩,
  ⟨(19/2), [(⟨3, by decide⟩,1), (⟨16, by decide⟩,7), (⟨8, by decide⟩,3), (⟨14, by decide⟩,6), (⟨10, by decide⟩,4), (⟨12, by decide⟩,5), (⟨19, by decide⟩,9), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,8), (⟨7, by decide⟩,3), (⟨20, by decide⟩,10), (⟨15, by decide⟩,7), (⟨9, by decide⟩,4), (⟨1, by decide⟩,1), (⟨4, by decide⟩,2), (⟨13, by decide⟩,6), (⟨11, by decide⟩,5), (⟨18, by decide⟩,9), (⟨6, by decide⟩,3)]⟩,
  ⟨(1239/130), [(⟨3, by decide⟩,1), (⟨16, by decide⟩,7), (⟨8, by decide⟩,3), (⟨14, by decide⟩,6), (⟨10, by decide⟩,4), (⟨12, by decide⟩,5), (⟨19, by decide⟩,9), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,8), (⟨7, by decide⟩,3), (⟨20, by decide⟩,10), (⟨15, by decide⟩,7), (⟨9, by decide⟩,4), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨13, by decide⟩,6), (⟨11, by decide⟩,5), (⟨18, by decide⟩,9), (⟨6, by decide⟩,3)]⟩,
  ⟨(191/20), [(⟨16, by decide⟩,7), (⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨14, by decide⟩,6), (⟨10, by decide⟩,4), (⟨12, by decide⟩,5), (⟨19, by decide⟩,9), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,8), (⟨7, by decide⟩,3), (⟨20, by decide⟩,10), (⟨15, by decide⟩,7), (⟨9, by decide⟩,4), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨13, by decide⟩,6), (⟨11, by decide⟩,5), (⟨18, by decide⟩,9), (⟨6, by decide⟩,3)]⟩,
  ⟨(669/70), [(⟨16, by decide⟩,7), (⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨14, by decide⟩,6), (⟨10, by decide⟩,4), (⟨12, by decide⟩,5), (⟨19, by decide⟩,9), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,8), (⟨7, by decide⟩,3), (⟨20, by decide⟩,10), (⟨15, by decide⟩,7), (⟨9, by decide⟩,4), (⟨4, by decide⟩,2), (⟨13, by decide⟩,6), (⟨1, by decide⟩,1), (⟨11, by decide⟩,5), (⟨18, by decide⟩,9), (⟨6, by decide⟩,3)]⟩,
  ⟨(287/30), [(⟨16, by decide⟩,7), (⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨14, by decide⟩,6), (⟨10, by decide⟩,4), (⟨19, by decide⟩,9), (⟨12, by decide⟩,5), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,8), (⟨7, by decide⟩,3), (⟨20, by decide⟩,10), (⟨15, by decide⟩,7), (⟨9, by decide⟩,4), (⟨4, by decide⟩,2), (⟨13, by decide⟩,6), (⟨1, by decide⟩,1), (⟨11, by decide⟩,5), (⟨18, by decide⟩,9), (⟨6, by decide⟩,3)]⟩,
  ⟨(48/5), [(⟨16, by decide⟩,7), (⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨14, by decide⟩,6), (⟨10, by decide⟩,4), (⟨19, by decide⟩,9), (⟨12, by decide⟩,5), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,8), (⟨7, by decide⟩,3), (⟨20, by decide⟩,10), (⟨15, by decide⟩,7), (⟨9, by decide⟩,4), (⟨13, by decide⟩,6), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨11, by decide⟩,5), (⟨18, by decide⟩,9), (⟨6, by decide⟩,3)]⟩
]
private theorem ramseyCells21Part26_checked :
    ramseyCellCheck 33 (3/10) (45/7) (48/5) (⟨0, by decide⟩ : Fin 21) (139/15)
      ramseyCells21Part26 = true := by decide +kernel

private def ramseyCells21Part27 : List (RamseyCell 21) := [
  ⟨(289/30), [(⟨16, by decide⟩,7), (⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨14, by decide⟩,6), (⟨10, by decide⟩,4), (⟨19, by decide⟩,9), (⟨12, by decide⟩,5), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,8), (⟨7, by decide⟩,3), (⟨20, by decide⟩,10), (⟨15, by decide⟩,7), (⟨9, by decide⟩,4), (⟨13, by decide⟩,6), (⟨4, by decide⟩,2), (⟨11, by decide⟩,5), (⟨1, by decide⟩,1), (⟨18, by decide⟩,9), (⟨6, by decide⟩,3)]⟩,
  ⟨(771/80), [(⟨16, by decide⟩,7), (⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨14, by decide⟩,6), (⟨19, by decide⟩,9), (⟨10, by decide⟩,4), (⟨12, by decide⟩,5), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,8), (⟨7, by decide⟩,3), (⟨20, by decide⟩,10), (⟨15, by decide⟩,7), (⟨9, by decide⟩,4), (⟨13, by decide⟩,6), (⟨4, by decide⟩,2), (⟨11, by decide⟩,5), (⟨1, by decide⟩,1), (⟨18, by decide⟩,9), (⟨6, by decide⟩,3)]⟩,
  ⟨(135/14), [(⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨14, by decide⟩,6), (⟨19, by decide⟩,9), (⟨10, by decide⟩,4), (⟨12, by decide⟩,5), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,8), (⟨7, by decide⟩,3), (⟨20, by decide⟩,10), (⟨15, by decide⟩,7), (⟨9, by decide⟩,4), (⟨13, by decide⟩,6), (⟨4, by decide⟩,2), (⟨11, by decide⟩,5), (⟨1, by decide⟩,1), (⟨18, by decide⟩,9), (⟨6, by decide⟩,3), (⟨16, by decide⟩,8)]⟩,
  ⟨(1257/130), [(⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨14, by decide⟩,6), (⟨19, by decide⟩,9), (⟨10, by decide⟩,4), (⟨12, by decide⟩,5), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,8), (⟨7, by decide⟩,3), (⟨20, by decide⟩,10), (⟨15, by decide⟩,7), (⟨9, by decide⟩,4), (⟨13, by decide⟩,6), (⟨11, by decide⟩,5), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,9), (⟨6, by decide⟩,3), (⟨16, by decide⟩,8)]⟩,
  ⟨(97/10), [(⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨14, by decide⟩,6), (⟨19, by decide⟩,9), (⟨10, by decide⟩,4), (⟨12, by decide⟩,5), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,8), (⟨20, by decide⟩,10), (⟨7, by decide⟩,3), (⟨15, by decide⟩,7), (⟨9, by decide⟩,4), (⟨13, by decide⟩,6), (⟨11, by decide⟩,5), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,9), (⟨6, by decide⟩,3), (⟨16, by decide⟩,8)]⟩,
  ⟨(1671/170), [(⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨14, by decide⟩,6), (⟨19, by decide⟩,9), (⟨10, by decide⟩,4), (⟨12, by decide⟩,5), (⟨5, by decide⟩,2), (⟨17, by decide⟩,8), (⟨2, by decide⟩,1), (⟨20, by decide⟩,10), (⟨7, by decide⟩,3), (⟨15, by decide⟩,7), (⟨9, by decide⟩,4), (⟨13, by decide⟩,6), (⟨11, by decide⟩,5), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,9), (⟨6, by decide⟩,3), (⟨16, by decide⟩,8)]⟩,
  ⟨(99/10), [(⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨14, by decide⟩,6), (⟨19, by decide⟩,9), (⟨10, by decide⟩,4), (⟨12, by decide⟩,5), (⟨5, by decide⟩,2), (⟨17, by decide⟩,8), (⟨2, by decide⟩,1), (⟨20, by decide⟩,10), (⟨7, by decide⟩,3), (⟨15, by decide⟩,7), (⟨9, by decide⟩,4), (⟨13, by decide⟩,6), (⟨11, by decide⟩,5), (⟨4, by decide⟩,2), (⟨18, by decide⟩,9), (⟨1, by decide⟩,1), (⟨6, by decide⟩,3), (⟨16, by decide⟩,8)]⟩,
  ⟨(1887/190), [(⟨19, by decide⟩,9), (⟨14, by decide⟩,6), (⟨8, by decide⟩,3), (⟨3, by decide⟩,1), (⟨12, by decide⟩,5), (⟨10, by decide⟩,4), (⟨17, by decide⟩,8), (⟨5, by decide⟩,2), (⟨20, by decide⟩,10), (⟨2, by decide⟩,1), (⟨15, by decide⟩,7), (⟨7, by decide⟩,3), (⟨13, by decide⟩,6), (⟨9, by decide⟩,4), (⟨11, by decide⟩,5), (⟨18, by decide⟩,9), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,8), (⟨6, by decide⟩,3)]⟩,
  ⟨(348/35), [(⟨14, by decide⟩,6), (⟨8, by decide⟩,3), (⟨3, by decide⟩,1), (⟨12, by decide⟩,5), (⟨10, by decide⟩,4), (⟨17, by decide⟩,8), (⟨5, by decide⟩,2), (⟨20, by decide⟩,10), (⟨2, by decide⟩,1), (⟨15, by decide⟩,7), (⟨7, by decide⟩,3), (⟨13, by decide⟩,6), (⟨9, by decide⟩,4), (⟨11, by decide⟩,5), (⟨18, by decide⟩,9), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,8), (⟨6, by decide⟩,3), (⟨19, by decide⟩,10)]⟩,
  ⟨(399/40), [(⟨8, by decide⟩,3), (⟨3, by decide⟩,1), (⟨12, by decide⟩,5), (⟨10, by decide⟩,4), (⟨17, by decide⟩,8), (⟨5, by decide⟩,2), (⟨20, by decide⟩,10), (⟨2, by decide⟩,1), (⟨15, by decide⟩,7), (⟨7, by decide⟩,3), (⟨13, by decide⟩,6), (⟨9, by decide⟩,4), (⟨11, by decide⟩,5), (⟨18, by decide⟩,9), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,8), (⟨6, by decide⟩,3), (⟨19, by decide⟩,10), (⟨14, by decide⟩,7)]⟩
]
private theorem ramseyCells21Part27_checked :
    ramseyCellCheck 33 (3/10) (45/7) (399/40) (⟨0, by decide⟩ : Fin 21) (48/5)
      ramseyCells21Part27 = true := by decide +kernel

private def ramseyCells21Part28 : List (RamseyCell 21) := [
  ⟨(101/10), [(⟨3, by decide⟩,1), (⟨12, by decide⟩,5), (⟨10, by decide⟩,4), (⟨17, by decide⟩,8), (⟨5, by decide⟩,2), (⟨20, by decide⟩,10), (⟨2, by decide⟩,1), (⟨15, by decide⟩,7), (⟨7, by decide⟩,3), (⟨13, by decide⟩,6), (⟨9, by decide⟩,4), (⟨11, by decide⟩,5), (⟨18, by decide⟩,9), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,8), (⟨6, by decide⟩,3), (⟨19, by decide⟩,10), (⟨14, by decide⟩,7), (⟨8, by decide⟩,4)]⟩,
  ⟨(1317/130), [(⟨12, by decide⟩,5), (⟨10, by decide⟩,4), (⟨17, by decide⟩,8), (⟨20, by decide⟩,10), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨15, by decide⟩,7), (⟨7, by decide⟩,3), (⟨13, by decide⟩,6), (⟨9, by decide⟩,4), (⟨11, by decide⟩,5), (⟨18, by decide⟩,9), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,8), (⟨6, by decide⟩,3), (⟨19, by decide⟩,10), (⟨14, by decide⟩,7), (⟨8, by decide⟩,4), (⟨3, by decide⟩,2)]⟩,
  ⟨(203/20), [(⟨12, by decide⟩,5), (⟨10, by decide⟩,4), (⟨17, by decide⟩,8), (⟨20, by decide⟩,10), (⟨5, by decide⟩,2), (⟨15, by decide⟩,7), (⟨2, by decide⟩,1), (⟨7, by decide⟩,3), (⟨13, by decide⟩,6), (⟨9, by decide⟩,4), (⟨11, by decide⟩,5), (⟨18, by decide⟩,9), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,8), (⟨6, by decide⟩,3), (⟨19, by decide⟩,10), (⟨14, by decide⟩,7), (⟨8, by decide⟩,4), (⟨3, by decide⟩,2)]⟩,
  ⟨(711/70), [(⟨10, by decide⟩,4), (⟨17, by decide⟩,8), (⟨20, by decide⟩,10), (⟨5, by decide⟩,2), (⟨15, by decide⟩,7), (⟨2, by decide⟩,1), (⟨7, by decide⟩,3), (⟨13, by decide⟩,6), (⟨9, by decide⟩,4), (⟨11, by decide⟩,5), (⟨18, by decide⟩,9), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,8), (⟨6, by decide⟩,3), (⟨19, by decide⟩,10), (⟨14, by decide⟩,7), (⟨8, by decide⟩,4), (⟨3, by decide⟩,2), (⟨12, by decide⟩,6)]⟩,
  ⟨(61/6), [(⟨10, by decide⟩,4), (⟨17, by decide⟩,8), (⟨20, by decide⟩,10), (⟨5, by decide⟩,2), (⟨15, by decide⟩,7), (⟨2, by decide⟩,1), (⟨7, by decide⟩,3), (⟨13, by decide⟩,6), (⟨9, by decide⟩,4), (⟨18, by decide⟩,9), (⟨11, by decide⟩,5), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,8), (⟨6, by decide⟩,3), (⟨19, by decide⟩,10), (⟨14, by decide⟩,7), (⟨8, by decide⟩,4), (⟨3, by decide⟩,2), (⟨12, by decide⟩,6)]⟩,
  ⟨(51/5), [(⟨10, by decide⟩,4), (⟨17, by decide⟩,8), (⟨20, by decide⟩,10), (⟨5, by decide⟩,2), (⟨15, by decide⟩,7), (⟨2, by decide⟩,1), (⟨7, by decide⟩,3), (⟨13, by decide⟩,6), (⟨9, by decide⟩,4), (⟨18, by decide⟩,9), (⟨11, by decide⟩,5), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,8), (⟨6, by decide⟩,3), (⟨19, by decide⟩,10), (⟨14, by decide⟩,7), (⟨8, by decide⟩,4), (⟨12, by decide⟩,6), (⟨3, by decide⟩,2)]⟩,
  ⟨(307/30), [(⟨17, by decide⟩,8), (⟨20, by decide⟩,10), (⟨5, by decide⟩,2), (⟨15, by decide⟩,7), (⟨2, by decide⟩,1), (⟨7, by decide⟩,3), (⟨13, by decide⟩,6), (⟨9, by decide⟩,4), (⟨18, by decide⟩,9), (⟨11, by decide⟩,5), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,8), (⟨6, by decide⟩,3), (⟨19, by decide⟩,10), (⟨14, by decide⟩,7), (⟨8, by decide⟩,4), (⟨12, by decide⟩,6), (⟨3, by decide⟩,2), (⟨10, by decide⟩,5)]⟩,
  ⟨(717/70), [(⟨17, by decide⟩,8), (⟨20, by decide⟩,10), (⟨5, by decide⟩,2), (⟨15, by decide⟩,7), (⟨2, by decide⟩,1), (⟨7, by decide⟩,3), (⟨13, by decide⟩,6), (⟨18, by decide⟩,9), (⟨9, by decide⟩,4), (⟨11, by decide⟩,5), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,8), (⟨6, by decide⟩,3), (⟨19, by decide⟩,10), (⟨14, by decide⟩,7), (⟨8, by decide⟩,4), (⟨12, by decide⟩,6), (⟨3, by decide⟩,2), (⟨10, by decide⟩,5)]⟩,
  ⟨(267/26), [(⟨17, by decide⟩,8), (⟨20, by decide⟩,10), (⟨5, by decide⟩,2), (⟨15, by decide⟩,7), (⟨2, by decide⟩,1), (⟨7, by decide⟩,3), (⟨13, by decide⟩,6), (⟨18, by decide⟩,9), (⟨9, by decide⟩,4), (⟨11, by decide⟩,5), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,8), (⟨6, by decide⟩,3), (⟨19, by decide⟩,10), (⟨14, by decide⟩,7), (⟨8, by decide⟩,4), (⟨12, by decide⟩,6), (⟨10, by decide⟩,5), (⟨3, by decide⟩,2)]⟩,
  ⟨(103/10), [(⟨17, by decide⟩,8), (⟨20, by decide⟩,10), (⟨5, by decide⟩,2), (⟨15, by decide⟩,7), (⟨2, by decide⟩,1), (⟨7, by decide⟩,3), (⟨13, by decide⟩,6), (⟨18, by decide⟩,9), (⟨9, by decide⟩,4), (⟨11, by decide⟩,5), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨6, by decide⟩,3), (⟨14, by decide⟩,7), (⟨8, by decide⟩,4), (⟨12, by decide⟩,6), (⟨10, by decide⟩,5), (⟨3, by decide⟩,2)]⟩
]
private theorem ramseyCells21Part28_checked :
    ramseyCellCheck 33 (3/10) (45/7) (103/10) (⟨0, by decide⟩ : Fin 21) (399/40)
      ramseyCells21Part28 = true := by decide +kernel

private def ramseyCells21Part29 : List (RamseyCell 21) := [
  ⟨(1773/170), [(⟨17, by decide⟩,8), (⟨20, by decide⟩,10), (⟨5, by decide⟩,2), (⟨15, by decide⟩,7), (⟨2, by decide⟩,1), (⟨7, by decide⟩,3), (⟨13, by decide⟩,6), (⟨18, by decide⟩,9), (⟨9, by decide⟩,4), (⟨11, by decide⟩,5), (⟨4, by decide⟩,2), (⟨16, by decide⟩,8), (⟨1, by decide⟩,1), (⟨19, by decide⟩,10), (⟨6, by decide⟩,3), (⟨14, by decide⟩,7), (⟨8, by decide⟩,4), (⟨12, by decide⟩,6), (⟨10, by decide⟩,5), (⟨3, by decide⟩,2)]⟩,
  ⟨(21/2), [(⟨20, by decide⟩,10), (⟨5, by decide⟩,2), (⟨15, by decide⟩,7), (⟨2, by decide⟩,1), (⟨7, by decide⟩,3), (⟨13, by decide⟩,6), (⟨18, by decide⟩,9), (⟨9, by decide⟩,4), (⟨11, by decide⟩,5), (⟨4, by decide⟩,2), (⟨16, by decide⟩,8), (⟨1, by decide⟩,1), (⟨19, by decide⟩,10), (⟨6, by decide⟩,3), (⟨14, by decide⟩,7), (⟨8, by decide⟩,4), (⟨12, by decide⟩,6), (⟨10, by decide⟩,5), (⟨3, by decide⟩,2), (⟨17, by decide⟩,9)]⟩,
  ⟨(1797/170), [(⟨15, by decide⟩,7), (⟨5, by decide⟩,2), (⟨18, by decide⟩,9), (⟨13, by decide⟩,6), (⟨7, by decide⟩,3), (⟨2, by decide⟩,1), (⟨11, by decide⟩,5), (⟨9, by decide⟩,4), (⟨16, by decide⟩,8), (⟨4, by decide⟩,2), (⟨19, by decide⟩,10), (⟨1, by decide⟩,1), (⟨14, by decide⟩,7), (⟨6, by decide⟩,3), (⟨12, by decide⟩,6), (⟨8, by decide⟩,4), (⟨10, by decide⟩,5), (⟨17, by decide⟩,9), (⟨3, by decide⟩,2), (⟨20, by decide⟩,11)]⟩,
  ⟨(107/10), [(⟨15, by decide⟩,7), (⟨5, by decide⟩,2), (⟨18, by decide⟩,9), (⟨13, by decide⟩,6), (⟨7, by decide⟩,3), (⟨2, by decide⟩,1), (⟨11, by decide⟩,5), (⟨9, by decide⟩,4), (⟨16, by decide⟩,8), (⟨4, by decide⟩,2), (⟨19, by decide⟩,10), (⟨1, by decide⟩,1), (⟨14, by decide⟩,7), (⟨6, by decide⟩,3), (⟨12, by decide⟩,6), (⟨8, by decide⟩,4), (⟨10, by decide⟩,5), (⟨17, by decide⟩,9), (⟨20, by decide⟩,11), (⟨3, by decide⟩,2)]⟩,
  ⟨(279/26), [(⟨15, by decide⟩,7), (⟨5, by decide⟩,2), (⟨18, by decide⟩,9), (⟨13, by decide⟩,6), (⟨7, by decide⟩,3), (⟨2, by decide⟩,1), (⟨11, by decide⟩,5), (⟨9, by decide⟩,4), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨14, by decide⟩,7), (⟨6, by decide⟩,3), (⟨12, by decide⟩,6), (⟨8, by decide⟩,4), (⟨10, by decide⟩,5), (⟨17, by decide⟩,9), (⟨20, by decide⟩,11), (⟨3, by decide⟩,2)]⟩,
  ⟨(753/70), [(⟨15, by decide⟩,7), (⟨5, by decide⟩,2), (⟨18, by decide⟩,9), (⟨13, by decide⟩,6), (⟨7, by decide⟩,3), (⟨2, by decide⟩,1), (⟨11, by decide⟩,5), (⟨9, by decide⟩,4), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨4, by decide⟩,2), (⟨14, by decide⟩,7), (⟨1, by decide⟩,1), (⟨6, by decide⟩,3), (⟨12, by decide⟩,6), (⟨8, by decide⟩,4), (⟨10, by decide⟩,5), (⟨17, by decide⟩,9), (⟨20, by decide⟩,11), (⟨3, by decide⟩,2)]⟩,
  ⟨(323/30), [(⟨15, by decide⟩,7), (⟨5, by decide⟩,2), (⟨18, by decide⟩,9), (⟨13, by decide⟩,6), (⟨7, by decide⟩,3), (⟨2, by decide⟩,1), (⟨11, by decide⟩,5), (⟨9, by decide⟩,4), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨4, by decide⟩,2), (⟨14, by decide⟩,7), (⟨1, by decide⟩,1), (⟨6, by decide⟩,3), (⟨12, by decide⟩,6), (⟨8, by decide⟩,4), (⟨17, by decide⟩,9), (⟨10, by decide⟩,5), (⟨20, by decide⟩,11), (⟨3, by decide⟩,2)]⟩,
  ⟨(54/5), [(⟨15, by decide⟩,7), (⟨5, by decide⟩,2), (⟨18, by decide⟩,9), (⟨13, by decide⟩,6), (⟨7, by decide⟩,3), (⟨11, by decide⟩,5), (⟨2, by decide⟩,1), (⟨9, by decide⟩,4), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨4, by decide⟩,2), (⟨14, by decide⟩,7), (⟨1, by decide⟩,1), (⟨6, by decide⟩,3), (⟨12, by decide⟩,6), (⟨8, by decide⟩,4), (⟨17, by decide⟩,9), (⟨10, by decide⟩,5), (⟨20, by decide⟩,11), (⟨3, by decide⟩,2)]⟩,
  ⟨(65/6), [(⟨15, by decide⟩,7), (⟨5, by decide⟩,2), (⟨18, by decide⟩,9), (⟨13, by decide⟩,6), (⟨7, by decide⟩,3), (⟨11, by decide⟩,5), (⟨2, by decide⟩,1), (⟨9, by decide⟩,4), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨4, by decide⟩,2), (⟨14, by decide⟩,7), (⟨1, by decide⟩,1), (⟨6, by decide⟩,3), (⟨12, by decide⟩,6), (⟨8, by decide⟩,4), (⟨17, by decide⟩,9), (⟨20, by decide⟩,11), (⟨10, by decide⟩,5), (⟨3, by decide⟩,2)]⟩,
  ⟨(759/70), [(⟨15, by decide⟩,7), (⟨5, by decide⟩,2), (⟨18, by decide⟩,9), (⟨13, by decide⟩,6), (⟨7, by decide⟩,3), (⟨11, by decide⟩,5), (⟨2, by decide⟩,1), (⟨9, by decide⟩,4), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨4, by decide⟩,2), (⟨14, by decide⟩,7), (⟨1, by decide⟩,1), (⟨6, by decide⟩,3), (⟨12, by decide⟩,6), (⟨17, by decide⟩,9), (⟨8, by decide⟩,4), (⟨20, by decide⟩,11), (⟨10, by decide⟩,5), (⟨3, by decide⟩,2)]⟩
]
private theorem ramseyCells21Part29_checked :
    ramseyCellCheck 33 (3/10) (45/7) (759/70) (⟨0, by decide⟩ : Fin 21) (103/10)
      ramseyCells21Part29 = true := by decide +kernel

private def ramseyCells21Part30 : List (RamseyCell 21) := [
  ⟨(217/20), [(⟨15, by decide⟩,7), (⟨5, by decide⟩,2), (⟨18, by decide⟩,9), (⟨13, by decide⟩,6), (⟨7, by decide⟩,3), (⟨11, by decide⟩,5), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨4, by decide⟩,2), (⟨14, by decide⟩,7), (⟨1, by decide⟩,1), (⟨6, by decide⟩,3), (⟨12, by decide⟩,6), (⟨17, by decide⟩,9), (⟨8, by decide⟩,4), (⟨20, by decide⟩,11), (⟨10, by decide⟩,5), (⟨3, by decide⟩,2)]⟩,
  ⟨(1413/130), [(⟨15, by decide⟩,7), (⟨5, by decide⟩,2), (⟨18, by decide⟩,9), (⟨13, by decide⟩,6), (⟨7, by decide⟩,3), (⟨11, by decide⟩,5), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨4, by decide⟩,2), (⟨14, by decide⟩,7), (⟨1, by decide⟩,1), (⟨6, by decide⟩,3), (⟨12, by decide⟩,6), (⟨17, by decide⟩,9), (⟨20, by decide⟩,11), (⟨8, by decide⟩,4), (⟨10, by decide⟩,5), (⟨3, by decide⟩,2)]⟩,
  ⟨(109/10), [(⟨15, by decide⟩,7), (⟨18, by decide⟩,9), (⟨5, by decide⟩,2), (⟨13, by decide⟩,6), (⟨7, by decide⟩,3), (⟨11, by decide⟩,5), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨4, by decide⟩,2), (⟨14, by decide⟩,7), (⟨1, by decide⟩,1), (⟨6, by decide⟩,3), (⟨12, by decide⟩,6), (⟨17, by decide⟩,9), (⟨20, by decide⟩,11), (⟨8, by decide⟩,4), (⟨10, by decide⟩,5), (⟨3, by decide⟩,2)]⟩,
  ⟨(441/40), [(⟨18, by decide⟩,9), (⟨5, by decide⟩,2), (⟨13, by decide⟩,6), (⟨7, by decide⟩,3), (⟨11, by decide⟩,5), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨4, by decide⟩,2), (⟨14, by decide⟩,7), (⟨1, by decide⟩,1), (⟨6, by decide⟩,3), (⟨12, by decide⟩,6), (⟨20, by decide⟩,11), (⟨17, by decide⟩,9), (⟨8, by decide⟩,4), (⟨10, by decide⟩,5), (⟨3, by decide⟩,2), (⟨15, by decide⟩,8)]⟩,
  ⟨(387/35), [(⟨18, by decide⟩,9), (⟨5, by decide⟩,2), (⟨13, by decide⟩,6), (⟨7, by decide⟩,3), (⟨11, by decide⟩,5), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨4, by decide⟩,2), (⟨14, by decide⟩,7), (⟨1, by decide⟩,1), (⟨6, by decide⟩,3), (⟨20, by decide⟩,11), (⟨12, by decide⟩,6), (⟨17, by decide⟩,9), (⟨8, by decide⟩,4), (⟨10, by decide⟩,5), (⟨3, by decide⟩,2), (⟨15, by decide⟩,8)]⟩,
  ⟨(2103/190), [(⟨18, by decide⟩,9), (⟨5, by decide⟩,2), (⟨13, by decide⟩,6), (⟨7, by decide⟩,3), (⟨11, by decide⟩,5), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨4, by decide⟩,2), (⟨14, by decide⟩,7), (⟨1, by decide⟩,1), (⟨20, by decide⟩,11), (⟨6, by decide⟩,3), (⟨12, by decide⟩,6), (⟨17, by decide⟩,9), (⟨8, by decide⟩,4), (⟨10, by decide⟩,5), (⟨3, by decide⟩,2), (⟨15, by decide⟩,8)]⟩,
  ⟨(111/10), [(⟨18, by decide⟩,9), (⟨5, by decide⟩,2), (⟨13, by decide⟩,6), (⟨7, by decide⟩,3), (⟨11, by decide⟩,5), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨4, by decide⟩,2), (⟨14, by decide⟩,7), (⟨20, by decide⟩,11), (⟨1, by decide⟩,1), (⟨6, by decide⟩,3), (⟨12, by decide⟩,6), (⟨17, by decide⟩,9), (⟨8, by decide⟩,4), (⟨10, by decide⟩,5), (⟨3, by decide⟩,2), (⟨15, by decide⟩,8)]⟩,
  ⟨(1899/170), [(⟨13, by decide⟩,6), (⟨5, by decide⟩,2), (⟨11, by decide⟩,5), (⟨7, by decide⟩,3), (⟨9, by decide⟩,4), (⟨16, by decide⟩,8), (⟨2, by decide⟩,1), (⟨19, by decide⟩,10), (⟨14, by decide⟩,7), (⟨4, by decide⟩,2), (⟨20, by decide⟩,11), (⟨17, by decide⟩,9), (⟨12, by decide⟩,6), (⟨6, by decide⟩,3), (⟨1, by decide⟩,1), (⟨10, by decide⟩,5), (⟨8, by decide⟩,4), (⟨15, by decide⟩,8), (⟨3, by decide⟩,2), (⟨18, by decide⟩,10)]⟩,
  ⟨(113/10), [(⟨13, by decide⟩,6), (⟨5, by decide⟩,2), (⟨11, by decide⟩,5), (⟨7, by decide⟩,3), (⟨9, by decide⟩,4), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨2, by decide⟩,1), (⟨14, by decide⟩,7), (⟨4, by decide⟩,2), (⟨20, by decide⟩,11), (⟨17, by decide⟩,9), (⟨12, by decide⟩,6), (⟨6, by decide⟩,3), (⟨1, by decide⟩,1), (⟨10, by decide⟩,5), (⟨8, by decide⟩,4), (⟨15, by decide⟩,8), (⟨3, by decide⟩,2), (⟨18, by decide⟩,10)]⟩,
  ⟨(1473/130), [(⟨13, by decide⟩,6), (⟨5, by decide⟩,2), (⟨11, by decide⟩,5), (⟨7, by decide⟩,3), (⟨9, by decide⟩,4), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨2, by decide⟩,1), (⟨14, by decide⟩,7), (⟨4, by decide⟩,2), (⟨20, by decide⟩,11), (⟨17, by decide⟩,9), (⟨12, by decide⟩,6), (⟨6, by decide⟩,3), (⟨1, by decide⟩,1), (⟨10, by decide⟩,5), (⟨8, by decide⟩,4), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨3, by decide⟩,2)]⟩
]
private theorem ramseyCells21Part30_checked :
    ramseyCellCheck 33 (3/10) (45/7) (1473/130) (⟨0, by decide⟩ : Fin 21) (759/70)
      ramseyCells21Part30 = true := by decide +kernel

private def ramseyCells21Part31 : List (RamseyCell 21) := [
  ⟨(159/14), [(⟨5, by decide⟩,2), (⟨11, by decide⟩,5), (⟨7, by decide⟩,3), (⟨9, by decide⟩,4), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨2, by decide⟩,1), (⟨14, by decide⟩,7), (⟨4, by decide⟩,2), (⟨20, by decide⟩,11), (⟨17, by decide⟩,9), (⟨12, by decide⟩,6), (⟨6, by decide⟩,3), (⟨1, by decide⟩,1), (⟨10, by decide⟩,5), (⟨8, by decide⟩,4), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨3, by decide⟩,2), (⟨13, by decide⟩,7)]⟩,
  ⟨(909/80), [(⟨5, by decide⟩,2), (⟨11, by decide⟩,5), (⟨7, by decide⟩,3), (⟨16, by decide⟩,8), (⟨9, by decide⟩,4), (⟨19, by decide⟩,10), (⟨2, by decide⟩,1), (⟨14, by decide⟩,7), (⟨4, by decide⟩,2), (⟨20, by decide⟩,11), (⟨17, by decide⟩,9), (⟨12, by decide⟩,6), (⟨6, by decide⟩,3), (⟨1, by decide⟩,1), (⟨10, by decide⟩,5), (⟨8, by decide⟩,4), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨3, by decide⟩,2), (⟨13, by decide⟩,7)]⟩,
  ⟨(341/30), [(⟨5, by decide⟩,2), (⟨11, by decide⟩,5), (⟨7, by decide⟩,3), (⟨16, by decide⟩,8), (⟨9, by decide⟩,4), (⟨19, by decide⟩,10), (⟨2, by decide⟩,1), (⟨14, by decide⟩,7), (⟨20, by decide⟩,11), (⟨4, by decide⟩,2), (⟨17, by decide⟩,9), (⟨12, by decide⟩,6), (⟨6, by decide⟩,3), (⟨1, by decide⟩,1), (⟨10, by decide⟩,5), (⟨8, by decide⟩,4), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨3, by decide⟩,2), (⟨13, by decide⟩,7)]⟩,
  ⟨(57/5), [(⟨5, by decide⟩,2), (⟨11, by decide⟩,5), (⟨7, by decide⟩,3), (⟨16, by decide⟩,8), (⟨9, by decide⟩,4), (⟨19, by decide⟩,10), (⟨2, by decide⟩,1), (⟨14, by decide⟩,7), (⟨20, by decide⟩,11), (⟨4, by decide⟩,2), (⟨17, by decide⟩,9), (⟨12, by decide⟩,6), (⟨6, by decide⟩,3), (⟨10, by decide⟩,5), (⟨1, by decide⟩,1), (⟨8, by decide⟩,4), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨3, by decide⟩,2), (⟨13, by decide⟩,7)]⟩,
  ⟨(343/30), [(⟨5, by decide⟩,2), (⟨11, by decide⟩,5), (⟨7, by decide⟩,3), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨14, by decide⟩,7), (⟨20, by decide⟩,11), (⟨4, by decide⟩,2), (⟨17, by decide⟩,9), (⟨12, by decide⟩,6), (⟨6, by decide⟩,3), (⟨10, by decide⟩,5), (⟨1, by decide⟩,1), (⟨8, by decide⟩,4), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨3, by decide⟩,2), (⟨13, by decide⟩,7)]⟩,
  ⟨(801/70), [(⟨5, by decide⟩,2), (⟨11, by decide⟩,5), (⟨16, by decide⟩,8), (⟨7, by decide⟩,3), (⟨19, by decide⟩,10), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨14, by decide⟩,7), (⟨20, by decide⟩,11), (⟨4, by decide⟩,2), (⟨17, by decide⟩,9), (⟨12, by decide⟩,6), (⟨6, by decide⟩,3), (⟨10, by decide⟩,5), (⟨1, by decide⟩,1), (⟨8, by decide⟩,4), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨3, by decide⟩,2), (⟨13, by decide⟩,7)]⟩,
  ⟨(229/20), [(⟨5, by decide⟩,2), (⟨11, by decide⟩,5), (⟨16, by decide⟩,8), (⟨7, by decide⟩,3), (⟨19, by decide⟩,10), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨14, by decide⟩,7), (⟨20, by decide⟩,11), (⟨4, by decide⟩,2), (⟨17, by decide⟩,9), (⟨12, by decide⟩,6), (⟨6, by decide⟩,3), (⟨10, by decide⟩,5), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨3, by decide⟩,2), (⟨13, by decide⟩,7)]⟩,
  ⟨(1491/130), [(⟨5, by decide⟩,2), (⟨11, by decide⟩,5), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨7, by decide⟩,3), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨14, by decide⟩,7), (⟨20, by decide⟩,11), (⟨4, by decide⟩,2), (⟨17, by decide⟩,9), (⟨12, by decide⟩,6), (⟨6, by decide⟩,3), (⟨10, by decide⟩,5), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨3, by decide⟩,2), (⟨13, by decide⟩,7)]⟩,
  ⟨(23/2), [(⟨5, by decide⟩,2), (⟨11, by decide⟩,5), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨7, by decide⟩,3), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨14, by decide⟩,7), (⟨20, by decide⟩,11), (⟨17, by decide⟩,9), (⟨4, by decide⟩,2), (⟨12, by decide⟩,6), (⟨6, by decide⟩,3), (⟨10, by decide⟩,5), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨3, by decide⟩,2), (⟨13, by decide⟩,7)]⟩,
  ⟨(93/8), [(⟨5, by decide⟩,2), (⟨11, by decide⟩,5), (⟨19, by decide⟩,10), (⟨16, by decide⟩,8), (⟨7, by decide⟩,3), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨14, by decide⟩,7), (⟨20, by decide⟩,11), (⟨17, by decide⟩,9), (⟨4, by decide⟩,2), (⟨12, by decide⟩,6), (⟨6, by decide⟩,3), (⟨10, by decide⟩,5), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨3, by decide⟩,2), (⟨13, by decide⟩,7)]⟩
]
private theorem ramseyCells21Part31_checked :
    ramseyCellCheck 33 (3/10) (45/7) (93/8) (⟨0, by decide⟩ : Fin 21) (1473/130)
      ramseyCells21Part31 = true := by decide +kernel

private def ramseyCells21Part32 : List (RamseyCell 21) := [
  ⟨(408/35), [(⟨5, by decide⟩,2), (⟨19, by decide⟩,10), (⟨11, by decide⟩,5), (⟨16, by decide⟩,8), (⟨7, by decide⟩,3), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨14, by decide⟩,7), (⟨20, by decide⟩,11), (⟨17, by decide⟩,9), (⟨4, by decide⟩,2), (⟨12, by decide⟩,6), (⟨6, by decide⟩,3), (⟨10, by decide⟩,5), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨3, by decide⟩,2), (⟨13, by decide⟩,7)]⟩,
  ⟨(2217/190), [(⟨19, by decide⟩,10), (⟨5, by decide⟩,2), (⟨11, by decide⟩,5), (⟨16, by decide⟩,8), (⟨7, by decide⟩,3), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨14, by decide⟩,7), (⟨20, by decide⟩,11), (⟨17, by decide⟩,9), (⟨4, by decide⟩,2), (⟨12, by decide⟩,6), (⟨6, by decide⟩,3), (⟨10, by decide⟩,5), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨3, by decide⟩,2), (⟨13, by decide⟩,7)]⟩,
  ⟨(117/10), [(⟨5, by decide⟩,2), (⟨11, by decide⟩,5), (⟨16, by decide⟩,8), (⟨7, by decide⟩,3), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨14, by decide⟩,7), (⟨20, by decide⟩,11), (⟨17, by decide⟩,9), (⟨4, by decide⟩,2), (⟨12, by decide⟩,6), (⟨6, by decide⟩,3), (⟨10, by decide⟩,5), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨3, by decide⟩,2), (⟨13, by decide⟩,7), (⟨19, by decide⟩,11)]⟩,
  ⟨(176/15), [(⟨9, by decide⟩,4), (⟨7, by decide⟩,3), (⟨14, by decide⟩,7), (⟨2, by decide⟩,1), (⟨20, by decide⟩,11), (⟨17, by decide⟩,9), (⟨12, by decide⟩,6), (⟨4, by decide⟩,2), (⟨10, by decide⟩,5), (⟨6, by decide⟩,3), (⟨8, by decide⟩,4), (⟨15, by decide⟩,8), (⟨1, by decide⟩,1), (⟨18, by decide⟩,10), (⟨13, by decide⟩,7), (⟨3, by decide⟩,2), (⟨19, by decide⟩,11), (⟨16, by decide⟩,9), (⟨11, by decide⟩,6), (⟨5, by decide⟩,3)]⟩,
  ⟨(2001/170), [(⟨9, by decide⟩,4), (⟨7, by decide⟩,3), (⟨14, by decide⟩,7), (⟨20, by decide⟩,11), (⟨2, by decide⟩,1), (⟨17, by decide⟩,9), (⟨12, by decide⟩,6), (⟨4, by decide⟩,2), (⟨10, by decide⟩,5), (⟨6, by decide⟩,3), (⟨8, by decide⟩,4), (⟨15, by decide⟩,8), (⟨1, by decide⟩,1), (⟨18, by decide⟩,10), (⟨13, by decide⟩,7), (⟨3, by decide⟩,2), (⟨19, by decide⟩,11), (⟨16, by decide⟩,9), (⟨11, by decide⟩,6), (⟨5, by decide⟩,3)]⟩,
  ⟨(59/5), [(⟨9, by decide⟩,4), (⟨7, by decide⟩,3), (⟨14, by decide⟩,7), (⟨20, by decide⟩,11), (⟨2, by decide⟩,1), (⟨17, by decide⟩,9), (⟨12, by decide⟩,6), (⟨4, by decide⟩,2), (⟨10, by decide⟩,5), (⟨6, by decide⟩,3), (⟨8, by decide⟩,4), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨1, by decide⟩,1), (⟨13, by decide⟩,7), (⟨3, by decide⟩,2), (⟨19, by decide⟩,11), (⟨16, by decide⟩,9), (⟨11, by decide⟩,6), (⟨5, by decide⟩,3)]⟩,
  ⟨(119/10), [(⟨9, by decide⟩,4), (⟨7, by decide⟩,3), (⟨20, by decide⟩,11), (⟨14, by decide⟩,7), (⟨2, by decide⟩,1), (⟨17, by decide⟩,9), (⟨12, by decide⟩,6), (⟨4, by decide⟩,2), (⟨10, by decide⟩,5), (⟨6, by decide⟩,3), (⟨8, by decide⟩,4), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨1, by decide⟩,1), (⟨13, by decide⟩,7), (⟨3, by decide⟩,2), (⟨19, by decide⟩,11), (⟨16, by decide⟩,9), (⟨11, by decide⟩,6), (⟨5, by decide⟩,3)]⟩,
  ⟨(837/70), [(⟨9, by decide⟩,4), (⟨7, by decide⟩,3), (⟨20, by decide⟩,11), (⟨14, by decide⟩,7), (⟨17, by decide⟩,9), (⟨2, by decide⟩,1), (⟨12, by decide⟩,6), (⟨4, by decide⟩,2), (⟨10, by decide⟩,5), (⟨6, by decide⟩,3), (⟨8, by decide⟩,4), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨1, by decide⟩,1), (⟨13, by decide⟩,7), (⟨3, by decide⟩,2), (⟨19, by decide⟩,11), (⟨16, by decide⟩,9), (⟨11, by decide⟩,6), (⟨5, by decide⟩,3)]⟩,
  ⟨(957/80), [(⟨9, by decide⟩,4), (⟨7, by decide⟩,3), (⟨20, by decide⟩,11), (⟨14, by decide⟩,7), (⟨17, by decide⟩,9), (⟨2, by decide⟩,1), (⟨12, by decide⟩,6), (⟨4, by decide⟩,2), (⟨10, by decide⟩,5), (⟨6, by decide⟩,3), (⟨15, by decide⟩,8), (⟨8, by decide⟩,4), (⟨18, by decide⟩,10), (⟨1, by decide⟩,1), (⟨13, by decide⟩,7), (⟨3, by decide⟩,2), (⟨19, by decide⟩,11), (⟨16, by decide⟩,9), (⟨11, by decide⟩,6), (⟨5, by decide⟩,3)]⟩,
  ⟨(359/30), [(⟨9, by decide⟩,4), (⟨7, by decide⟩,3), (⟨20, by decide⟩,11), (⟨14, by decide⟩,7), (⟨17, by decide⟩,9), (⟨2, by decide⟩,1), (⟨12, by decide⟩,6), (⟨4, by decide⟩,2), (⟨10, by decide⟩,5), (⟨6, by decide⟩,3), (⟨15, by decide⟩,8), (⟨8, by decide⟩,4), (⟨18, by decide⟩,10), (⟨1, by decide⟩,1), (⟨13, by decide⟩,7), (⟨19, by decide⟩,11), (⟨3, by decide⟩,2), (⟨16, by decide⟩,9), (⟨11, by decide⟩,6), (⟨5, by decide⟩,3)]⟩
]
private theorem ramseyCells21Part32_checked :
    ramseyCellCheck 33 (3/10) (45/7) (359/30) (⟨0, by decide⟩ : Fin 21) (93/8)
      ramseyCells21Part32 = true := by decide +kernel

private def ramseyCells21Part33 : List (RamseyCell 21) := [
  ⟨12, [(⟨7, by decide⟩,3), (⟨20, by decide⟩,11), (⟨14, by decide⟩,7), (⟨17, by decide⟩,9), (⟨2, by decide⟩,1), (⟨12, by decide⟩,6), (⟨4, by decide⟩,2), (⟨10, by decide⟩,5), (⟨6, by decide⟩,3), (⟨15, by decide⟩,8), (⟨8, by decide⟩,4), (⟨18, by decide⟩,10), (⟨1, by decide⟩,1), (⟨13, by decide⟩,7), (⟨19, by decide⟩,11), (⟨3, by decide⟩,2), (⟨16, by decide⟩,9), (⟨11, by decide⟩,6), (⟨5, by decide⟩,3), (⟨9, by decide⟩,5)]⟩,
  ⟨(361/30), [(⟨7, by decide⟩,3), (⟨20, by decide⟩,11), (⟨14, by decide⟩,7), (⟨17, by decide⟩,9), (⟨2, by decide⟩,1), (⟨12, by decide⟩,6), (⟨4, by decide⟩,2), (⟨10, by decide⟩,5), (⟨6, by decide⟩,3), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨13, by decide⟩,7), (⟨19, by decide⟩,11), (⟨3, by decide⟩,2), (⟨16, by decide⟩,9), (⟨11, by decide⟩,6), (⟨5, by decide⟩,3), (⟨9, by decide⟩,5)]⟩,
  ⟨(843/70), [(⟨7, by decide⟩,3), (⟨20, by decide⟩,11), (⟨14, by decide⟩,7), (⟨17, by decide⟩,9), (⟨2, by decide⟩,1), (⟨12, by decide⟩,6), (⟨4, by decide⟩,2), (⟨10, by decide⟩,5), (⟨15, by decide⟩,8), (⟨6, by decide⟩,3), (⟨18, by decide⟩,10), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨13, by decide⟩,7), (⟨19, by decide⟩,11), (⟨3, by decide⟩,2), (⟨16, by decide⟩,9), (⟨11, by decide⟩,6), (⟨5, by decide⟩,3), (⟨9, by decide⟩,5)]⟩,
  ⟨(241/20), [(⟨20, by decide⟩,11), (⟨14, by decide⟩,7), (⟨17, by decide⟩,9), (⟨2, by decide⟩,1), (⟨12, by decide⟩,6), (⟨4, by decide⟩,2), (⟨10, by decide⟩,5), (⟨15, by decide⟩,8), (⟨6, by decide⟩,3), (⟨18, by decide⟩,10), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨13, by decide⟩,7), (⟨19, by decide⟩,11), (⟨3, by decide⟩,2), (⟨16, by decide⟩,9), (⟨11, by decide⟩,6), (⟨5, by decide⟩,3), (⟨9, by decide⟩,5), (⟨7, by decide⟩,4)]⟩,
  ⟨(1569/130), [(⟨20, by decide⟩,11), (⟨14, by decide⟩,7), (⟨17, by decide⟩,9), (⟨2, by decide⟩,1), (⟨12, by decide⟩,6), (⟨4, by decide⟩,2), (⟨10, by decide⟩,5), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨6, by decide⟩,3), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨13, by decide⟩,7), (⟨19, by decide⟩,11), (⟨3, by decide⟩,2), (⟨16, by decide⟩,9), (⟨11, by decide⟩,6), (⟨5, by decide⟩,3), (⟨9, by decide⟩,5), (⟨7, by decide⟩,4)]⟩,
  ⟨(121/10), [(⟨20, by decide⟩,11), (⟨14, by decide⟩,7), (⟨17, by decide⟩,9), (⟨2, by decide⟩,1), (⟨12, by decide⟩,6), (⟨4, by decide⟩,2), (⟨10, by decide⟩,5), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨6, by decide⟩,3), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨13, by decide⟩,7), (⟨19, by decide⟩,11), (⟨16, by decide⟩,9), (⟨3, by decide⟩,2), (⟨11, by decide⟩,6), (⟨5, by decide⟩,3), (⟨9, by decide⟩,5), (⟨7, by decide⟩,4)]⟩,
  ⟨(243/20), [(⟨20, by decide⟩,11), (⟨14, by decide⟩,7), (⟨17, by decide⟩,9), (⟨2, by decide⟩,1), (⟨12, by decide⟩,6), (⟨4, by decide⟩,2), (⟨10, by decide⟩,5), (⟨18, by decide⟩,10), (⟨15, by decide⟩,8), (⟨6, by decide⟩,3), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨13, by decide⟩,7), (⟨19, by decide⟩,11), (⟨16, by decide⟩,9), (⟨3, by decide⟩,2), (⟨11, by decide⟩,6), (⟨5, by decide⟩,3), (⟨9, by decide⟩,5), (⟨7, by decide⟩,4)]⟩,
  ⟨(1587/130), [(⟨14, by decide⟩,7), (⟨17, by decide⟩,9), (⟨2, by decide⟩,1), (⟨12, by decide⟩,6), (⟨4, by decide⟩,2), (⟨10, by decide⟩,5), (⟨18, by decide⟩,10), (⟨15, by decide⟩,8), (⟨6, by decide⟩,3), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨13, by decide⟩,7), (⟨19, by decide⟩,11), (⟨16, by decide⟩,9), (⟨3, by decide⟩,2), (⟨11, by decide⟩,6), (⟨5, by decide⟩,3), (⟨9, by decide⟩,5), (⟨7, by decide⟩,4), (⟨20, by decide⟩,12)]⟩,
  ⟨(489/40), [(⟨14, by decide⟩,7), (⟨17, by decide⟩,9), (⟨2, by decide⟩,1), (⟨12, by decide⟩,6), (⟨4, by decide⟩,2), (⟨10, by decide⟩,5), (⟨18, by decide⟩,10), (⟨15, by decide⟩,8), (⟨6, by decide⟩,3), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨13, by decide⟩,7), (⟨19, by decide⟩,11), (⟨16, by decide⟩,9), (⟨3, by decide⟩,2), (⟨11, by decide⟩,6), (⟨5, by decide⟩,3), (⟨9, by decide⟩,5), (⟨20, by decide⟩,12), (⟨7, by decide⟩,4)]⟩,
  ⟨(429/35), [(⟨14, by decide⟩,7), (⟨17, by decide⟩,9), (⟨2, by decide⟩,1), (⟨12, by decide⟩,6), (⟨4, by decide⟩,2), (⟨18, by decide⟩,10), (⟨10, by decide⟩,5), (⟨15, by decide⟩,8), (⟨6, by decide⟩,3), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨13, by decide⟩,7), (⟨19, by decide⟩,11), (⟨16, by decide⟩,9), (⟨3, by decide⟩,2), (⟨11, by decide⟩,6), (⟨5, by decide⟩,3), (⟨9, by decide⟩,5), (⟨20, by decide⟩,12), (⟨7, by decide⟩,4)]⟩
]
private theorem ramseyCells21Part33_checked :
    ramseyCellCheck 33 (3/10) (45/7) (429/35) (⟨0, by decide⟩ : Fin 21) (359/30)
      ramseyCells21Part33 = true := by decide +kernel

private def ramseyCells21Part34 : List (RamseyCell 21) := [
  ⟨(123/10), [(⟨14, by decide⟩,7), (⟨17, by decide⟩,9), (⟨2, by decide⟩,1), (⟨12, by decide⟩,6), (⟨18, by decide⟩,10), (⟨4, by decide⟩,2), (⟨10, by decide⟩,5), (⟨15, by decide⟩,8), (⟨6, by decide⟩,3), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨13, by decide⟩,7), (⟨19, by decide⟩,11), (⟨16, by decide⟩,9), (⟨3, by decide⟩,2), (⟨11, by decide⟩,6), (⟨5, by decide⟩,3), (⟨9, by decide⟩,5), (⟨20, by decide⟩,12), (⟨7, by decide⟩,4)]⟩,
  ⟨(37/3), [(⟨17, by decide⟩,9), (⟨12, by decide⟩,6), (⟨2, by decide⟩,1), (⟨18, by decide⟩,10), (⟨15, by decide⟩,8), (⟨10, by decide⟩,5), (⟨4, by decide⟩,2), (⟨8, by decide⟩,4), (⟨6, by decide⟩,3), (⟨13, by decide⟩,7), (⟨1, by decide⟩,1), (⟨19, by decide⟩,11), (⟨16, by decide⟩,9), (⟨11, by decide⟩,6), (⟨3, by decide⟩,2), (⟨20, by decide⟩,12), (⟨9, by decide⟩,5), (⟨5, by decide⟩,3), (⟨7, by decide⟩,4), (⟨14, by decide⟩,8)]⟩,
  ⟨(2103/170), [(⟨17, by decide⟩,9), (⟨12, by decide⟩,6), (⟨2, by decide⟩,1), (⟨18, by decide⟩,10), (⟨15, by decide⟩,8), (⟨10, by decide⟩,5), (⟨4, by decide⟩,2), (⟨8, by decide⟩,4), (⟨6, by decide⟩,3), (⟨13, by decide⟩,7), (⟨19, by decide⟩,11), (⟨1, by decide⟩,1), (⟨16, by decide⟩,9), (⟨11, by decide⟩,6), (⟨3, by decide⟩,2), (⟨20, by decide⟩,12), (⟨9, by decide⟩,5), (⟨5, by decide⟩,3), (⟨7, by decide⟩,4), (⟨14, by decide⟩,8)]⟩,
  ⟨(62/5), [(⟨12, by decide⟩,6), (⟨2, by decide⟩,1), (⟨18, by decide⟩,10), (⟨15, by decide⟩,8), (⟨10, by decide⟩,5), (⟨4, by decide⟩,2), (⟨8, by decide⟩,4), (⟨6, by decide⟩,3), (⟨13, by decide⟩,7), (⟨19, by decide⟩,11), (⟨1, by decide⟩,1), (⟨16, by decide⟩,9), (⟨11, by decide⟩,6), (⟨3, by decide⟩,2), (⟨20, by decide⟩,12), (⟨9, by decide⟩,5), (⟨5, by decide⟩,3), (⟨7, by decide⟩,4), (⟨14, by decide⟩,8), (⟨17, by decide⟩,10)]⟩,
  ⟨(25/2), [(⟨12, by decide⟩,6), (⟨2, by decide⟩,1), (⟨18, by decide⟩,10), (⟨15, by decide⟩,8), (⟨10, by decide⟩,5), (⟨4, by decide⟩,2), (⟨8, by decide⟩,4), (⟨6, by decide⟩,3), (⟨19, by decide⟩,11), (⟨13, by decide⟩,7), (⟨1, by decide⟩,1), (⟨16, by decide⟩,9), (⟨11, by decide⟩,6), (⟨3, by decide⟩,2), (⟨20, by decide⟩,12), (⟨9, by decide⟩,5), (⟨5, by decide⟩,3), (⟨7, by decide⟩,4), (⟨14, by decide⟩,8), (⟨17, by decide⟩,10)]⟩,
  ⟨(2127/170), [(⟨12, by decide⟩,6), (⟨2, by decide⟩,1), (⟨18, by decide⟩,10), (⟨15, by decide⟩,8), (⟨10, by decide⟩,5), (⟨4, by decide⟩,2), (⟨8, by decide⟩,4), (⟨6, by decide⟩,3), (⟨19, by decide⟩,11), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨1, by decide⟩,1), (⟨11, by decide⟩,6), (⟨3, by decide⟩,2), (⟨20, by decide⟩,12), (⟨9, by decide⟩,5), (⟨5, by decide⟩,3), (⟨7, by decide⟩,4), (⟨14, by decide⟩,8), (⟨17, by decide⟩,10)]⟩,
  ⟨(879/70), [(⟨12, by decide⟩,6), (⟨2, by decide⟩,1), (⟨18, by decide⟩,10), (⟨15, by decide⟩,8), (⟨10, by decide⟩,5), (⟨4, by decide⟩,2), (⟨8, by decide⟩,4), (⟨6, by decide⟩,3), (⟨19, by decide⟩,11), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨1, by decide⟩,1), (⟨11, by decide⟩,6), (⟨20, by decide⟩,12), (⟨3, by decide⟩,2), (⟨9, by decide⟩,5), (⟨5, by decide⟩,3), (⟨7, by decide⟩,4), (⟨14, by decide⟩,8), (⟨17, by decide⟩,10)]⟩,
  ⟨(201/16), [(⟨12, by decide⟩,6), (⟨2, by decide⟩,1), (⟨18, by decide⟩,10), (⟨15, by decide⟩,8), (⟨10, by decide⟩,5), (⟨4, by decide⟩,2), (⟨8, by decide⟩,4), (⟨6, by decide⟩,3), (⟨19, by decide⟩,11), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨1, by decide⟩,1), (⟨11, by decide⟩,6), (⟨20, by decide⟩,12), (⟨3, by decide⟩,2), (⟨9, by decide⟩,5), (⟨5, by decide⟩,3), (⟨14, by decide⟩,8), (⟨7, by decide⟩,4), (⟨17, by decide⟩,10)]⟩,
  ⟨(63/5), [(⟨12, by decide⟩,6), (⟨18, by decide⟩,10), (⟨2, by decide⟩,1), (⟨15, by decide⟩,8), (⟨10, by decide⟩,5), (⟨4, by decide⟩,2), (⟨8, by decide⟩,4), (⟨6, by decide⟩,3), (⟨19, by decide⟩,11), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨1, by decide⟩,1), (⟨11, by decide⟩,6), (⟨20, by decide⟩,12), (⟨3, by decide⟩,2), (⟨9, by decide⟩,5), (⟨5, by decide⟩,3), (⟨14, by decide⟩,8), (⟨7, by decide⟩,4), (⟨17, by decide⟩,10)]⟩,
  ⟨(379/30), [(⟨12, by decide⟩,6), (⟨18, by decide⟩,10), (⟨2, by decide⟩,1), (⟨15, by decide⟩,8), (⟨10, by decide⟩,5), (⟨4, by decide⟩,2), (⟨8, by decide⟩,4), (⟨6, by decide⟩,3), (⟨19, by decide⟩,11), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨1, by decide⟩,1), (⟨11, by decide⟩,6), (⟨20, by decide⟩,12), (⟨3, by decide⟩,2), (⟨9, by decide⟩,5), (⟨5, by decide⟩,3), (⟨14, by decide⟩,8), (⟨17, by decide⟩,10), (⟨7, by decide⟩,4)]⟩
]
private theorem ramseyCells21Part34_checked :
    ramseyCellCheck 33 (3/10) (45/7) (379/30) (⟨0, by decide⟩ : Fin 21) (429/35)
      ramseyCells21Part34 = true := by decide +kernel

private def ramseyCells21Part35 : List (RamseyCell 21) := [
  ⟨(253/20), [(⟨12, by decide⟩,6), (⟨18, by decide⟩,10), (⟨2, by decide⟩,1), (⟨15, by decide⟩,8), (⟨10, by decide⟩,5), (⟨4, by decide⟩,2), (⟨8, by decide⟩,4), (⟨6, by decide⟩,3), (⟨19, by decide⟩,11), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨1, by decide⟩,1), (⟨11, by decide⟩,6), (⟨20, by decide⟩,12), (⟨3, by decide⟩,2), (⟨9, by decide⟩,5), (⟨14, by decide⟩,8), (⟨5, by decide⟩,3), (⟨17, by decide⟩,10), (⟨7, by decide⟩,4)]⟩,
  ⟨(1647/130), [(⟨12, by decide⟩,6), (⟨18, by decide⟩,10), (⟨2, by decide⟩,1), (⟨15, by decide⟩,8), (⟨10, by decide⟩,5), (⟨4, by decide⟩,2), (⟨8, by decide⟩,4), (⟨6, by decide⟩,3), (⟨19, by decide⟩,11), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨1, by decide⟩,1), (⟨11, by decide⟩,6), (⟨20, by decide⟩,12), (⟨3, by decide⟩,2), (⟨9, by decide⟩,5), (⟨14, by decide⟩,8), (⟨17, by decide⟩,10), (⟨5, by decide⟩,3), (⟨7, by decide⟩,4)]⟩,
  ⟨(127/10), [(⟨12, by decide⟩,6), (⟨18, by decide⟩,10), (⟨15, by decide⟩,8), (⟨2, by decide⟩,1), (⟨10, by decide⟩,5), (⟨4, by decide⟩,2), (⟨8, by decide⟩,4), (⟨6, by decide⟩,3), (⟨19, by decide⟩,11), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨1, by decide⟩,1), (⟨11, by decide⟩,6), (⟨20, by decide⟩,12), (⟨3, by decide⟩,2), (⟨9, by decide⟩,5), (⟨14, by decide⟩,8), (⟨17, by decide⟩,10), (⟨5, by decide⟩,3), (⟨7, by decide⟩,4)]⟩,
  ⟨(2433/190), [(⟨12, by decide⟩,6), (⟨18, by decide⟩,10), (⟨15, by decide⟩,8), (⟨2, by decide⟩,1), (⟨10, by decide⟩,5), (⟨4, by decide⟩,2), (⟨8, by decide⟩,4), (⟨6, by decide⟩,3), (⟨19, by decide⟩,11), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨1, by decide⟩,1), (⟨20, by decide⟩,12), (⟨11, by decide⟩,6), (⟨3, by decide⟩,2), (⟨9, by decide⟩,5), (⟨17, by decide⟩,10), (⟨14, by decide⟩,8), (⟨5, by decide⟩,3), (⟨7, by decide⟩,4)]⟩,
  ⟨(333/26), [(⟨12, by decide⟩,6), (⟨18, by decide⟩,10), (⟨15, by decide⟩,8), (⟨2, by decide⟩,1), (⟨10, by decide⟩,5), (⟨4, by decide⟩,2), (⟨8, by decide⟩,4), (⟨6, by decide⟩,3), (⟨19, by decide⟩,11), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨20, by decide⟩,12), (⟨1, by decide⟩,1), (⟨11, by decide⟩,6), (⟨3, by decide⟩,2), (⟨9, by decide⟩,5), (⟨17, by decide⟩,10), (⟨14, by decide⟩,8), (⟨5, by decide⟩,3), (⟨7, by decide⟩,4)]⟩,
  ⟨(513/40), [(⟨12, by decide⟩,6), (⟨18, by decide⟩,10), (⟨15, by decide⟩,8), (⟨2, by decide⟩,1), (⟨10, by decide⟩,5), (⟨4, by decide⟩,2), (⟨8, by decide⟩,4), (⟨19, by decide⟩,11), (⟨6, by decide⟩,3), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨20, by decide⟩,12), (⟨1, by decide⟩,1), (⟨11, by decide⟩,6), (⟨3, by decide⟩,2), (⟨9, by decide⟩,5), (⟨17, by decide⟩,10), (⟨14, by decide⟩,8), (⟨5, by decide⟩,3), (⟨7, by decide⟩,4)]⟩,
  ⟨(90/7), [(⟨12, by decide⟩,6), (⟨18, by decide⟩,10), (⟨15, by decide⟩,8), (⟨2, by decide⟩,1), (⟨10, by decide⟩,5), (⟨4, by decide⟩,2), (⟨8, by decide⟩,4), (⟨19, by decide⟩,11), (⟨6, by decide⟩,3), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨20, by decide⟩,12), (⟨1, by decide⟩,1), (⟨11, by decide⟩,6), (⟨3, by decide⟩,2), (⟨17, by decide⟩,10), (⟨9, by decide⟩,5), (⟨14, by decide⟩,8), (⟨5, by decide⟩,3), (⟨7, by decide⟩,4)]⟩,
  ⟨(129/10), [(⟨12, by decide⟩,6), (⟨18, by decide⟩,10), (⟨15, by decide⟩,8), (⟨2, by decide⟩,1), (⟨10, by decide⟩,5), (⟨4, by decide⟩,2), (⟨8, by decide⟩,4), (⟨19, by decide⟩,11), (⟨6, by decide⟩,3), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨20, by decide⟩,12), (⟨1, by decide⟩,1), (⟨11, by decide⟩,6), (⟨17, by decide⟩,10), (⟨3, by decide⟩,2), (⟨9, by decide⟩,5), (⟨14, by decide⟩,8), (⟨5, by decide⟩,3), (⟨7, by decide⟩,4)]⟩,
  ⟨(194/15), [(⟨18, by decide⟩,10), (⟨15, by decide⟩,8), (⟨10, by decide⟩,5), (⟨2, by decide⟩,1), (⟨19, by decide⟩,11), (⟨8, by decide⟩,4), (⟨4, by decide⟩,2), (⟨6, by decide⟩,3), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨20, by decide⟩,12), (⟨11, by decide⟩,6), (⟨1, by decide⟩,1), (⟨17, by decide⟩,10), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨3, by decide⟩,2), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨12, by decide⟩,7)]⟩,
  ⟨13, [(⟨15, by decide⟩,8), (⟨10, by decide⟩,5), (⟨2, by decide⟩,1), (⟨19, by decide⟩,11), (⟨8, by decide⟩,4), (⟨4, by decide⟩,2), (⟨6, by decide⟩,3), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨20, by decide⟩,12), (⟨11, by decide⟩,6), (⟨1, by decide⟩,1), (⟨17, by decide⟩,10), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨3, by decide⟩,2), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨12, by decide⟩,7), (⟨18, by decide⟩,11)]⟩
]
private theorem ramseyCells21Part35_checked :
    ramseyCellCheck 33 (3/10) (45/7) 13 (⟨0, by decide⟩ : Fin 21) (379/30)
      ramseyCells21Part35 = true := by decide +kernel

private def ramseyCells21Part36 : List (RamseyCell 21) := [
  ⟨(131/10), [(⟨15, by decide⟩,8), (⟨10, by decide⟩,5), (⟨2, by decide⟩,1), (⟨19, by decide⟩,11), (⟨8, by decide⟩,4), (⟨4, by decide⟩,2), (⟨6, by decide⟩,3), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨20, by decide⟩,12), (⟨11, by decide⟩,6), (⟨1, by decide⟩,1), (⟨17, by decide⟩,10), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨3, by decide⟩,2), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨18, by decide⟩,11), (⟨12, by decide⟩,7)]⟩,
  ⟨(2229/170), [(⟨10, by decide⟩,5), (⟨2, by decide⟩,1), (⟨19, by decide⟩,11), (⟨8, by decide⟩,4), (⟨4, by decide⟩,2), (⟨6, by decide⟩,3), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨20, by decide⟩,12), (⟨11, by decide⟩,6), (⟨1, by decide⟩,1), (⟨17, by decide⟩,10), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨3, by decide⟩,2), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨18, by decide⟩,11), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9)]⟩,
  ⟨(921/70), [(⟨10, by decide⟩,5), (⟨19, by decide⟩,11), (⟨2, by decide⟩,1), (⟨8, by decide⟩,4), (⟨4, by decide⟩,2), (⟨6, by decide⟩,3), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨20, by decide⟩,12), (⟨11, by decide⟩,6), (⟨1, by decide⟩,1), (⟨17, by decide⟩,10), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨3, by decide⟩,2), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨18, by decide⟩,11), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9)]⟩,
  ⟨(1053/80), [(⟨10, by decide⟩,5), (⟨19, by decide⟩,11), (⟨2, by decide⟩,1), (⟨8, by decide⟩,4), (⟨4, by decide⟩,2), (⟨13, by decide⟩,7), (⟨6, by decide⟩,3), (⟨16, by decide⟩,9), (⟨20, by decide⟩,12), (⟨11, by decide⟩,6), (⟨1, by decide⟩,1), (⟨17, by decide⟩,10), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨3, by decide⟩,2), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨18, by decide⟩,11), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9)]⟩,
  ⟨(66/5), [(⟨10, by decide⟩,5), (⟨19, by decide⟩,11), (⟨2, by decide⟩,1), (⟨8, by decide⟩,4), (⟨4, by decide⟩,2), (⟨13, by decide⟩,7), (⟨6, by decide⟩,3), (⟨16, by decide⟩,9), (⟨20, by decide⟩,12), (⟨11, by decide⟩,6), (⟨17, by decide⟩,10), (⟨1, by decide⟩,1), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨3, by decide⟩,2), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨18, by decide⟩,11), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9)]⟩,
  ⟨(397/30), [(⟨10, by decide⟩,5), (⟨19, by decide⟩,11), (⟨2, by decide⟩,1), (⟨8, by decide⟩,4), (⟨4, by decide⟩,2), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨6, by decide⟩,3), (⟨20, by decide⟩,12), (⟨11, by decide⟩,6), (⟨17, by decide⟩,10), (⟨1, by decide⟩,1), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨3, by decide⟩,2), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨18, by decide⟩,11), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9)]⟩,
  ⟨(53/4), [(⟨10, by decide⟩,5), (⟨19, by decide⟩,11), (⟨2, by decide⟩,1), (⟨8, by decide⟩,4), (⟨13, by decide⟩,7), (⟨4, by decide⟩,2), (⟨16, by decide⟩,9), (⟨6, by decide⟩,3), (⟨20, by decide⟩,12), (⟨11, by decide⟩,6), (⟨17, by decide⟩,10), (⟨1, by decide⟩,1), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨3, by decide⟩,2), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨18, by decide⟩,11), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9)]⟩,
  ⟨(345/26), [(⟨10, by decide⟩,5), (⟨19, by decide⟩,11), (⟨2, by decide⟩,1), (⟨8, by decide⟩,4), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨4, by decide⟩,2), (⟨6, by decide⟩,3), (⟨20, by decide⟩,12), (⟨11, by decide⟩,6), (⟨17, by decide⟩,10), (⟨1, by decide⟩,1), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨3, by decide⟩,2), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨18, by decide⟩,11), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9)]⟩,
  ⟨(133/10), [(⟨10, by decide⟩,5), (⟨19, by decide⟩,11), (⟨2, by decide⟩,1), (⟨8, by decide⟩,4), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨4, by decide⟩,2), (⟨6, by decide⟩,3), (⟨20, by decide⟩,12), (⟨11, by decide⟩,6), (⟨17, by decide⟩,10), (⟨14, by decide⟩,8), (⟨1, by decide⟩,1), (⟨9, by decide⟩,5), (⟨3, by decide⟩,2), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨18, by decide⟩,11), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9)]⟩,
  ⟨(2547/190), [(⟨19, by decide⟩,11), (⟨10, by decide⟩,5), (⟨2, by decide⟩,1), (⟨8, by decide⟩,4), (⟨16, by decide⟩,9), (⟨13, by decide⟩,7), (⟨4, by decide⟩,2), (⟨6, by decide⟩,3), (⟨20, by decide⟩,12), (⟨11, by decide⟩,6), (⟨17, by decide⟩,10), (⟨14, by decide⟩,8), (⟨1, by decide⟩,1), (⟨9, by decide⟩,5), (⟨3, by decide⟩,2), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨18, by decide⟩,11), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9)]⟩
]
private theorem ramseyCells21Part36_checked :
    ramseyCellCheck 33 (3/10) (45/7) (2547/190) (⟨0, by decide⟩ : Fin 21) 13
      ramseyCells21Part36 = true := by decide +kernel

private def ramseyCells21Part37 : List (RamseyCell 21) := [
  ⟨(1743/130), [(⟨10, by decide⟩,5), (⟨2, by decide⟩,1), (⟨8, by decide⟩,4), (⟨16, by decide⟩,9), (⟨13, by decide⟩,7), (⟨4, by decide⟩,2), (⟨6, by decide⟩,3), (⟨20, by decide⟩,12), (⟨11, by decide⟩,6), (⟨17, by decide⟩,10), (⟨14, by decide⟩,8), (⟨1, by decide⟩,1), (⟨9, by decide⟩,5), (⟨3, by decide⟩,2), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨18, by decide⟩,11), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12)]⟩,
  ⟨(939/70), [(⟨10, by decide⟩,5), (⟨2, by decide⟩,1), (⟨8, by decide⟩,4), (⟨16, by decide⟩,9), (⟨13, by decide⟩,7), (⟨4, by decide⟩,2), (⟨6, by decide⟩,3), (⟨20, by decide⟩,12), (⟨11, by decide⟩,6), (⟨17, by decide⟩,10), (⟨14, by decide⟩,8), (⟨1, by decide⟩,1), (⟨9, by decide⟩,5), (⟨3, by decide⟩,2), (⟨7, by decide⟩,4), (⟨18, by decide⟩,11), (⟨5, by decide⟩,3), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12)]⟩,
  ⟨(537/40), [(⟨10, by decide⟩,5), (⟨2, by decide⟩,1), (⟨8, by decide⟩,4), (⟨16, by decide⟩,9), (⟨13, by decide⟩,7), (⟨4, by decide⟩,2), (⟨20, by decide⟩,12), (⟨6, by decide⟩,3), (⟨11, by decide⟩,6), (⟨17, by decide⟩,10), (⟨14, by decide⟩,8), (⟨1, by decide⟩,1), (⟨9, by decide⟩,5), (⟨3, by decide⟩,2), (⟨7, by decide⟩,4), (⟨18, by decide⟩,11), (⟨5, by decide⟩,3), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12)]⟩,
  ⟨(471/35), [(⟨10, by decide⟩,5), (⟨2, by decide⟩,1), (⟨16, by decide⟩,9), (⟨8, by decide⟩,4), (⟨13, by decide⟩,7), (⟨20, by decide⟩,12), (⟨4, by decide⟩,2), (⟨6, by decide⟩,3), (⟨11, by decide⟩,6), (⟨17, by decide⟩,10), (⟨14, by decide⟩,8), (⟨1, by decide⟩,1), (⟨9, by decide⟩,5), (⟨3, by decide⟩,2), (⟨7, by decide⟩,4), (⟨18, by decide⟩,11), (⟨5, by decide⟩,3), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12)]⟩,
  ⟨(27/2), [(⟨10, by decide⟩,5), (⟨16, by decide⟩,9), (⟨2, by decide⟩,1), (⟨8, by decide⟩,4), (⟨13, by decide⟩,7), (⟨20, by decide⟩,12), (⟨4, by decide⟩,2), (⟨6, by decide⟩,3), (⟨11, by decide⟩,6), (⟨17, by decide⟩,10), (⟨14, by decide⟩,8), (⟨1, by decide⟩,1), (⟨9, by decide⟩,5), (⟨3, by decide⟩,2), (⟨7, by decide⟩,4), (⟨18, by decide⟩,11), (⟨5, by decide⟩,3), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12)]⟩,
  ⟨(407/30), [(⟨16, by decide⟩,9), (⟨13, by decide⟩,7), (⟨8, by decide⟩,4), (⟨2, by decide⟩,1), (⟨20, by decide⟩,12), (⟨6, by decide⟩,3), (⟨4, by decide⟩,2), (⟨11, by decide⟩,6), (⟨17, by decide⟩,10), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨1, by decide⟩,1), (⟨18, by decide⟩,11), (⟨7, by decide⟩,4), (⟨3, by decide⟩,2), (⟨5, by decide⟩,3), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12), (⟨10, by decide⟩,6)]⟩,
  ⟨(68/5), [(⟨16, by decide⟩,9), (⟨13, by decide⟩,7), (⟨8, by decide⟩,4), (⟨20, by decide⟩,12), (⟨2, by decide⟩,1), (⟨6, by decide⟩,3), (⟨4, by decide⟩,2), (⟨11, by decide⟩,6), (⟨17, by decide⟩,10), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨1, by decide⟩,1), (⟨18, by decide⟩,11), (⟨7, by decide⟩,4), (⟨3, by decide⟩,2), (⟨5, by decide⟩,3), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12), (⟨10, by decide⟩,6)]⟩,
  ⟨(957/70), [(⟨16, by decide⟩,9), (⟨13, by decide⟩,7), (⟨20, by decide⟩,12), (⟨8, by decide⟩,4), (⟨2, by decide⟩,1), (⟨6, by decide⟩,3), (⟨4, by decide⟩,2), (⟨17, by decide⟩,10), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨1, by decide⟩,1), (⟨18, by decide⟩,11), (⟨7, by decide⟩,4), (⟨3, by decide⟩,2), (⟨5, by decide⟩,3), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12), (⟨10, by decide⟩,6)]⟩,
  ⟨(2331/170), [(⟨16, by decide⟩,9), (⟨20, by decide⟩,12), (⟨13, by decide⟩,7), (⟨8, by decide⟩,4), (⟨2, by decide⟩,1), (⟨6, by decide⟩,3), (⟨4, by decide⟩,2), (⟨17, by decide⟩,10), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨1, by decide⟩,1), (⟨18, by decide⟩,11), (⟨7, by decide⟩,4), (⟨3, by decide⟩,2), (⟨5, by decide⟩,3), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12), (⟨10, by decide⟩,6)]⟩,
  ⟨(963/70), [(⟨16, by decide⟩,9), (⟨20, by decide⟩,12), (⟨13, by decide⟩,7), (⟨8, by decide⟩,4), (⟨2, by decide⟩,1), (⟨6, by decide⟩,3), (⟨4, by decide⟩,2), (⟨17, by decide⟩,10), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨18, by decide⟩,11), (⟨1, by decide⟩,1), (⟨7, by decide⟩,4), (⟨3, by decide⟩,2), (⟨5, by decide⟩,3), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12), (⟨10, by decide⟩,6)]⟩
]
private theorem ramseyCells21Part37_checked :
    ramseyCellCheck 33 (3/10) (45/7) (963/70) (⟨0, by decide⟩ : Fin 21) (2547/190)
      ramseyCells21Part37 = true := by decide +kernel

private def ramseyCells21Part38 : List (RamseyCell 21) := [
  ⟨(1101/80), [(⟨16, by decide⟩,9), (⟨20, by decide⟩,12), (⟨13, by decide⟩,7), (⟨8, by decide⟩,4), (⟨2, by decide⟩,1), (⟨6, by decide⟩,3), (⟨4, by decide⟩,2), (⟨17, by decide⟩,10), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨18, by decide⟩,11), (⟨1, by decide⟩,1), (⟨7, by decide⟩,4), (⟨3, by decide⟩,2), (⟨12, by decide⟩,7), (⟨5, by decide⟩,3), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12), (⟨10, by decide⟩,6)]⟩,
  ⟨(69/5), [(⟨20, by decide⟩,12), (⟨13, by decide⟩,7), (⟨8, by decide⟩,4), (⟨2, by decide⟩,1), (⟨6, by decide⟩,3), (⟨4, by decide⟩,2), (⟨17, by decide⟩,10), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨18, by decide⟩,11), (⟨1, by decide⟩,1), (⟨7, by decide⟩,4), (⟨3, by decide⟩,2), (⟨12, by decide⟩,7), (⟨5, by decide⟩,3), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12), (⟨10, by decide⟩,6), (⟨16, by decide⟩,10)]⟩,
  ⟨(83/6), [(⟨13, by decide⟩,7), (⟨8, by decide⟩,4), (⟨2, by decide⟩,1), (⟨6, by decide⟩,3), (⟨4, by decide⟩,2), (⟨17, by decide⟩,10), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨18, by decide⟩,11), (⟨1, by decide⟩,1), (⟨7, by decide⟩,4), (⟨3, by decide⟩,2), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9), (⟨5, by decide⟩,3), (⟨19, by decide⟩,12), (⟨10, by decide⟩,6), (⟨16, by decide⟩,10), (⟨20, by decide⟩,13)]⟩,
  ⟨(277/20), [(⟨13, by decide⟩,7), (⟨8, by decide⟩,4), (⟨2, by decide⟩,1), (⟨6, by decide⟩,3), (⟨4, by decide⟩,2), (⟨17, by decide⟩,10), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨18, by decide⟩,11), (⟨1, by decide⟩,1), (⟨7, by decide⟩,4), (⟨12, by decide⟩,7), (⟨3, by decide⟩,2), (⟨15, by decide⟩,9), (⟨5, by decide⟩,3), (⟨19, by decide⟩,12), (⟨10, by decide⟩,6), (⟨16, by decide⟩,10), (⟨20, by decide⟩,13)]⟩,
  ⟨(1803/130), [(⟨13, by decide⟩,7), (⟨8, by decide⟩,4), (⟨2, by decide⟩,1), (⟨6, by decide⟩,3), (⟨4, by decide⟩,2), (⟨17, by decide⟩,10), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨18, by decide⟩,11), (⟨1, by decide⟩,1), (⟨7, by decide⟩,4), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9), (⟨3, by decide⟩,2), (⟨5, by decide⟩,3), (⟨19, by decide⟩,12), (⟨10, by decide⟩,6), (⟨16, by decide⟩,10), (⟨20, by decide⟩,13)]⟩,
  ⟨(139/10), [(⟨8, by decide⟩,4), (⟨2, by decide⟩,1), (⟨6, by decide⟩,3), (⟨4, by decide⟩,2), (⟨17, by decide⟩,10), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨18, by decide⟩,11), (⟨1, by decide⟩,1), (⟨7, by decide⟩,4), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9), (⟨3, by decide⟩,2), (⟨5, by decide⟩,3), (⟨19, by decide⟩,12), (⟨10, by decide⟩,6), (⟨16, by decide⟩,10), (⟨20, by decide⟩,13), (⟨13, by decide⟩,8)]⟩,
  ⟨(279/20), [(⟨8, by decide⟩,4), (⟨2, by decide⟩,1), (⟨6, by decide⟩,3), (⟨4, by decide⟩,2), (⟨17, by decide⟩,10), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨1, by decide⟩,1), (⟨7, by decide⟩,4), (⟨15, by decide⟩,9), (⟨12, by decide⟩,7), (⟨3, by decide⟩,2), (⟨5, by decide⟩,3), (⟨19, by decide⟩,12), (⟨10, by decide⟩,6), (⟨16, by decide⟩,10), (⟨20, by decide⟩,13), (⟨13, by decide⟩,8)]⟩,
  ⟨(1821/130), [(⟨8, by decide⟩,4), (⟨2, by decide⟩,1), (⟨6, by decide⟩,3), (⟨4, by decide⟩,2), (⟨17, by decide⟩,10), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨1, by decide⟩,1), (⟨7, by decide⟩,4), (⟨15, by decide⟩,9), (⟨12, by decide⟩,7), (⟨3, by decide⟩,2), (⟨5, by decide⟩,3), (⟨19, by decide⟩,12), (⟨10, by decide⟩,6), (⟨20, by decide⟩,13), (⟨16, by decide⟩,10), (⟨13, by decide⟩,8)]⟩,
  ⟨(981/70), [(⟨8, by decide⟩,4), (⟨2, by decide⟩,1), (⟨6, by decide⟩,3), (⟨17, by decide⟩,10), (⟨4, by decide⟩,2), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨1, by decide⟩,1), (⟨7, by decide⟩,4), (⟨15, by decide⟩,9), (⟨12, by decide⟩,7), (⟨3, by decide⟩,2), (⟨5, by decide⟩,3), (⟨19, by decide⟩,12), (⟨10, by decide⟩,6), (⟨20, by decide⟩,13), (⟨16, by decide⟩,10), (⟨13, by decide⟩,8)]⟩,
  ⟨(561/40), [(⟨8, by decide⟩,4), (⟨2, by decide⟩,1), (⟨6, by decide⟩,3), (⟨17, by decide⟩,10), (⟨4, by decide⟩,2), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨1, by decide⟩,1), (⟨7, by decide⟩,4), (⟨15, by decide⟩,9), (⟨12, by decide⟩,7), (⟨3, by decide⟩,2), (⟨19, by decide⟩,12), (⟨5, by decide⟩,3), (⟨10, by decide⟩,6), (⟨20, by decide⟩,13), (⟨16, by decide⟩,10), (⟨13, by decide⟩,8)]⟩
]
private theorem ramseyCells21Part38_checked :
    ramseyCellCheck 33 (3/10) (45/7) (561/40) (⟨0, by decide⟩ : Fin 21) (963/70)
      ramseyCells21Part38 = true := by decide +kernel

private def ramseyCells21Part39 : List (RamseyCell 21) := [
  ⟨(492/35), [(⟨8, by decide⟩,4), (⟨2, by decide⟩,1), (⟨6, by decide⟩,3), (⟨17, by decide⟩,10), (⟨4, by decide⟩,2), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨1, by decide⟩,1), (⟨15, by decide⟩,9), (⟨7, by decide⟩,4), (⟨12, by decide⟩,7), (⟨19, by decide⟩,12), (⟨3, by decide⟩,2), (⟨5, by decide⟩,3), (⟨10, by decide⟩,6), (⟨20, by decide⟩,13), (⟨16, by decide⟩,10), (⟨13, by decide⟩,8)]⟩,
  ⟨(141/10), [(⟨8, by decide⟩,4), (⟨2, by decide⟩,1), (⟨6, by decide⟩,3), (⟨17, by decide⟩,10), (⟨4, by decide⟩,2), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨15, by decide⟩,9), (⟨1, by decide⟩,1), (⟨7, by decide⟩,4), (⟨12, by decide⟩,7), (⟨19, by decide⟩,12), (⟨3, by decide⟩,2), (⟨5, by decide⟩,3), (⟨10, by decide⟩,6), (⟨20, by decide⟩,13), (⟨16, by decide⟩,10), (⟨13, by decide⟩,8)]⟩,
  ⟨(85/6), [(⟨17, by decide⟩,10), (⟨6, by decide⟩,3), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨15, by decide⟩,9), (⟨12, by decide⟩,7), (⟨7, by decide⟩,4), (⟨1, by decide⟩,1), (⟨19, by decide⟩,12), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨20, by decide⟩,13), (⟨10, by decide⟩,6), (⟨16, by decide⟩,10), (⟨13, by decide⟩,8), (⟨8, by decide⟩,5)]⟩,
  ⟨(71/5), [(⟨17, by decide⟩,10), (⟨6, by decide⟩,3), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨15, by decide⟩,9), (⟨12, by decide⟩,7), (⟨7, by decide⟩,4), (⟨19, by decide⟩,12), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨20, by decide⟩,13), (⟨10, by decide⟩,6), (⟨16, by decide⟩,10), (⟨13, by decide⟩,8), (⟨8, by decide⟩,5)]⟩,
  ⟨(999/70), [(⟨17, by decide⟩,10), (⟨6, by decide⟩,3), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨15, by decide⟩,9), (⟨12, by decide⟩,7), (⟨19, by decide⟩,12), (⟨7, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨20, by decide⟩,13), (⟨16, by decide⟩,10), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨8, by decide⟩,5)]⟩,
  ⟨(2433/170), [(⟨17, by decide⟩,10), (⟨6, by decide⟩,3), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12), (⟨12, by decide⟩,7), (⟨7, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨20, by decide⟩,13), (⟨16, by decide⟩,10), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨8, by decide⟩,5)]⟩,
  ⟨(201/14), [(⟨6, by decide⟩,3), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12), (⟨12, by decide⟩,7), (⟨7, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨20, by decide⟩,13), (⟨16, by decide⟩,10), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨8, by decide⟩,5), (⟨17, by decide⟩,11)]⟩,
  ⟨(72/5), [(⟨6, by decide⟩,3), (⟨2, by decide⟩,1), (⟨11, by decide⟩,6), (⟨4, by decide⟩,2), (⟨14, by decide⟩,8), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12), (⟨12, by decide⟩,7), (⟨7, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨20, by decide⟩,13), (⟨16, by decide⟩,10), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨8, by decide⟩,5), (⟨17, by decide⟩,11)]⟩,
  ⟨(433/30), [(⟨6, by decide⟩,3), (⟨2, by decide⟩,1), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨4, by decide⟩,2), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12), (⟨12, by decide⟩,7), (⟨7, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨20, by decide⟩,13), (⟨16, by decide⟩,10), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨8, by decide⟩,5), (⟨17, by decide⟩,11)]⟩,
  ⟨(289/20), [(⟨6, by decide⟩,3), (⟨11, by decide⟩,6), (⟨2, by decide⟩,1), (⟨14, by decide⟩,8), (⟨4, by decide⟩,2), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12), (⟨12, by decide⟩,7), (⟨7, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨20, by decide⟩,13), (⟨16, by decide⟩,10), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨8, by decide⟩,5), (⟨17, by decide⟩,11)]⟩
]
private theorem ramseyCells21Part39_checked :
    ramseyCellCheck 33 (3/10) (45/7) (289/20) (⟨0, by decide⟩ : Fin 21) (561/40)
      ramseyCells21Part39 = true := by decide +kernel

private def ramseyCells21Part40 : List (RamseyCell 21) := [
  ⟨(2457/170), [(⟨6, by decide⟩,3), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12), (⟨12, by decide⟩,7), (⟨7, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨20, by decide⟩,13), (⟨16, by decide⟩,10), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨8, by decide⟩,5), (⟨17, by decide⟩,11)]⟩,
  ⟨(29/2), [(⟨6, by decide⟩,3), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12), (⟨12, by decide⟩,7), (⟨7, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨20, by decide⟩,13), (⟨3, by decide⟩,2), (⟨16, by decide⟩,10), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨8, by decide⟩,5), (⟨17, by decide⟩,11)]⟩,
  ⟨(2763/190), [(⟨6, by decide⟩,3), (⟨14, by decide⟩,8), (⟨11, by decide⟩,6), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12), (⟨12, by decide⟩,7), (⟨7, by decide⟩,4), (⟨1, by decide⟩,1), (⟨20, by decide⟩,13), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨16, by decide⟩,10), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5)]⟩,
  ⟨(291/20), [(⟨6, by decide⟩,3), (⟨14, by decide⟩,8), (⟨11, by decide⟩,6), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12), (⟨12, by decide⟩,7), (⟨7, by decide⟩,4), (⟨20, by decide⟩,13), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨16, by decide⟩,10), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5)]⟩,
  ⟨(1899/130), [(⟨6, by decide⟩,3), (⟨14, by decide⟩,8), (⟨11, by decide⟩,6), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨19, by decide⟩,12), (⟨15, by decide⟩,9), (⟨12, by decide⟩,7), (⟨7, by decide⟩,4), (⟨20, by decide⟩,13), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨16, by decide⟩,10), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5)]⟩,
  ⟨(1023/70), [(⟨6, by decide⟩,3), (⟨14, by decide⟩,8), (⟨11, by decide⟩,6), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨19, by decide⟩,12), (⟨15, by decide⟩,9), (⟨12, by decide⟩,7), (⟨7, by decide⟩,4), (⟨20, by decide⟩,13), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨16, by decide⟩,10), (⟨3, by decide⟩,2), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5)]⟩,
  ⟨(117/8), [(⟨6, by decide⟩,3), (⟨14, by decide⟩,8), (⟨11, by decide⟩,6), (⟨2, by decide⟩,1), (⟨18, by decide⟩,11), (⟨4, by decide⟩,2), (⟨9, by decide⟩,5), (⟨19, by decide⟩,12), (⟨15, by decide⟩,9), (⟨12, by decide⟩,7), (⟨7, by decide⟩,4), (⟨20, by decide⟩,13), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨16, by decide⟩,10), (⟨3, by decide⟩,2), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5)]⟩,
  ⟨(513/35), [(⟨14, by decide⟩,8), (⟨6, by decide⟩,3), (⟨11, by decide⟩,6), (⟨18, by decide⟩,11), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨9, by decide⟩,5), (⟨19, by decide⟩,12), (⟨15, by decide⟩,9), (⟨12, by decide⟩,7), (⟨7, by decide⟩,4), (⟨20, by decide⟩,13), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨16, by decide⟩,10), (⟨3, by decide⟩,2), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5)]⟩,
  ⟨(147/10), [(⟨6, by decide⟩,3), (⟨11, by decide⟩,6), (⟨18, by decide⟩,11), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨9, by decide⟩,5), (⟨19, by decide⟩,12), (⟨15, by decide⟩,9), (⟨12, by decide⟩,7), (⟨7, by decide⟩,4), (⟨20, by decide⟩,13), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨16, by decide⟩,10), (⟨3, by decide⟩,2), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5), (⟨14, by decide⟩,9)]⟩,
  ⟨(1917/130), [(⟨18, by decide⟩,11), (⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨19, by decide⟩,12), (⟨9, by decide⟩,5), (⟨15, by decide⟩,9), (⟨12, by decide⟩,7), (⟨7, by decide⟩,4), (⟨20, by decide⟩,13), (⟨16, by decide⟩,10), (⟨5, by decide⟩,3), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5), (⟨14, by decide⟩,9), (⟨11, by decide⟩,7), (⟨6, by decide⟩,4)]⟩
]
private theorem ramseyCells21Part40_checked :
    ramseyCellCheck 33 (3/10) (45/7) (1917/130) (⟨0, by decide⟩ : Fin 21) (289/20)
      ramseyCells21Part40 = true := by decide +kernel

private def ramseyCells21Part41 : List (RamseyCell 21) := [
  ⟨(443/30), [(⟨18, by decide⟩,11), (⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨19, by decide⟩,12), (⟨9, by decide⟩,5), (⟨15, by decide⟩,9), (⟨12, by decide⟩,7), (⟨20, by decide⟩,13), (⟨7, by decide⟩,4), (⟨16, by decide⟩,10), (⟨5, by decide⟩,3), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5), (⟨14, by decide⟩,9), (⟨11, by decide⟩,7), (⟨6, by decide⟩,4)]⟩,
  ⟨(74/5), [(⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨19, by decide⟩,12), (⟨9, by decide⟩,5), (⟨15, by decide⟩,9), (⟨12, by decide⟩,7), (⟨20, by decide⟩,13), (⟨7, by decide⟩,4), (⟨16, by decide⟩,10), (⟨5, by decide⟩,3), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5), (⟨14, by decide⟩,9), (⟨11, by decide⟩,7), (⟨6, by decide⟩,4), (⟨18, by decide⟩,12)]⟩,
  ⟨(1041/70), [(⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨19, by decide⟩,12), (⟨15, by decide⟩,9), (⟨9, by decide⟩,5), (⟨12, by decide⟩,7), (⟨20, by decide⟩,13), (⟨7, by decide⟩,4), (⟨16, by decide⟩,10), (⟨5, by decide⟩,3), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5), (⟨14, by decide⟩,9), (⟨11, by decide⟩,7), (⟨18, by decide⟩,12), (⟨6, by decide⟩,4)]⟩,
  ⟨(1047/70), [(⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨19, by decide⟩,12), (⟨15, by decide⟩,9), (⟨9, by decide⟩,5), (⟨12, by decide⟩,7), (⟨20, by decide⟩,13), (⟨7, by decide⟩,4), (⟨16, by decide⟩,10), (⟨5, by decide⟩,3), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5), (⟨14, by decide⟩,9), (⟨18, by decide⟩,12), (⟨11, by decide⟩,7), (⟨6, by decide⟩,4)]⟩,
  ⟨15, [(⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨19, by decide⟩,12), (⟨15, by decide⟩,9), (⟨9, by decide⟩,5), (⟨12, by decide⟩,7), (⟨20, by decide⟩,13), (⟨7, by decide⟩,4), (⟨16, by decide⟩,10), (⟨5, by decide⟩,3), (⟨1, by decide⟩,1), (⟨10, by decide⟩,6), (⟨3, by decide⟩,2), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5), (⟨14, by decide⟩,9), (⟨18, by decide⟩,12), (⟨11, by decide⟩,7), (⟨6, by decide⟩,4)]⟩,
  ⟨(451/30), [(⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨19, by decide⟩,12), (⟨15, by decide⟩,9), (⟨9, by decide⟩,5), (⟨12, by decide⟩,7), (⟨20, by decide⟩,13), (⟨7, by decide⟩,4), (⟨16, by decide⟩,10), (⟨5, by decide⟩,3), (⟨1, by decide⟩,1), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨3, by decide⟩,2), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5), (⟨14, by decide⟩,9), (⟨18, by decide⟩,12), (⟨11, by decide⟩,7), (⟨6, by decide⟩,4)]⟩,
  ⟨(301/20), [(⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨19, by decide⟩,12), (⟨15, by decide⟩,9), (⟨9, by decide⟩,5), (⟨12, by decide⟩,7), (⟨20, by decide⟩,13), (⟨7, by decide⟩,4), (⟨16, by decide⟩,10), (⟨5, by decide⟩,3), (⟨10, by decide⟩,6), (⟨1, by decide⟩,1), (⟨13, by decide⟩,8), (⟨3, by decide⟩,2), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5), (⟨14, by decide⟩,9), (⟨18, by decide⟩,12), (⟨11, by decide⟩,7), (⟨6, by decide⟩,4)]⟩,
  ⟨(2559/170), [(⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨19, by decide⟩,12), (⟨15, by decide⟩,9), (⟨9, by decide⟩,5), (⟨12, by decide⟩,7), (⟨20, by decide⟩,13), (⟨7, by decide⟩,4), (⟨16, by decide⟩,10), (⟨5, by decide⟩,3), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5), (⟨14, by decide⟩,9), (⟨18, by decide⟩,12), (⟨11, by decide⟩,7), (⟨6, by decide⟩,4)]⟩,
  ⟨(151/10), [(⟨4, by decide⟩,2), (⟨19, by decide⟩,12), (⟨2, by decide⟩,1), (⟨15, by decide⟩,9), (⟨9, by decide⟩,5), (⟨12, by decide⟩,7), (⟨20, by decide⟩,13), (⟨7, by decide⟩,4), (⟨16, by decide⟩,10), (⟨5, by decide⟩,3), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5), (⟨14, by decide⟩,9), (⟨18, by decide⟩,12), (⟨11, by decide⟩,7), (⟨6, by decide⟩,4)]⟩,
  ⟨(2877/190), [(⟨19, by decide⟩,12), (⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨15, by decide⟩,9), (⟨9, by decide⟩,5), (⟨12, by decide⟩,7), (⟨20, by decide⟩,13), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨13, by decide⟩,8), (⟨10, by decide⟩,6), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5), (⟨14, by decide⟩,9), (⟨18, by decide⟩,12), (⟨11, by decide⟩,7), (⟨6, by decide⟩,4)]⟩
]
private theorem ramseyCells21Part41_checked :
    ramseyCellCheck 33 (3/10) (45/7) (2877/190) (⟨0, by decide⟩ : Fin 21) (1917/130)
      ramseyCells21Part41 = true := by decide +kernel

private def ramseyCells21Part42 : List (RamseyCell 21) := [
  ⟨(303/20), [(⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨15, by decide⟩,9), (⟨9, by decide⟩,5), (⟨12, by decide⟩,7), (⟨20, by decide⟩,13), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨13, by decide⟩,8), (⟨10, by decide⟩,6), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5), (⟨14, by decide⟩,9), (⟨18, by decide⟩,12), (⟨11, by decide⟩,7), (⟨6, by decide⟩,4), (⟨19, by decide⟩,13)]⟩,
  ⟨(1977/130), [(⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨15, by decide⟩,9), (⟨9, by decide⟩,5), (⟨20, by decide⟩,13), (⟨12, by decide⟩,7), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨13, by decide⟩,8), (⟨10, by decide⟩,6), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5), (⟨18, by decide⟩,12), (⟨14, by decide⟩,9), (⟨11, by decide⟩,7), (⟨6, by decide⟩,4), (⟨19, by decide⟩,13)]⟩,
  ⟨(213/14), [(⟨4, by decide⟩,2), (⟨15, by decide⟩,9), (⟨2, by decide⟩,1), (⟨9, by decide⟩,5), (⟨20, by decide⟩,13), (⟨12, by decide⟩,7), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨13, by decide⟩,8), (⟨10, by decide⟩,6), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5), (⟨18, by decide⟩,12), (⟨14, by decide⟩,9), (⟨11, by decide⟩,7), (⟨6, by decide⟩,4), (⟨19, by decide⟩,13)]⟩,
  ⟨(609/40), [(⟨4, by decide⟩,2), (⟨15, by decide⟩,9), (⟨2, by decide⟩,1), (⟨9, by decide⟩,5), (⟨20, by decide⟩,13), (⟨12, by decide⟩,7), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨13, by decide⟩,8), (⟨10, by decide⟩,6), (⟨1, by decide⟩,1), (⟨17, by decide⟩,11), (⟨3, by decide⟩,2), (⟨8, by decide⟩,5), (⟨18, by decide⟩,12), (⟨14, by decide⟩,9), (⟨11, by decide⟩,7), (⟨6, by decide⟩,4), (⟨19, by decide⟩,13)]⟩,
  ⟨(153/10), [(⟨4, by decide⟩,2), (⟨15, by decide⟩,9), (⟨2, by decide⟩,1), (⟨9, by decide⟩,5), (⟨20, by decide⟩,13), (⟨12, by decide⟩,7), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨13, by decide⟩,8), (⟨5, by decide⟩,3), (⟨10, by decide⟩,6), (⟨17, by decide⟩,11), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨8, by decide⟩,5), (⟨18, by decide⟩,12), (⟨14, by decide⟩,9), (⟨11, by decide⟩,7), (⟨6, by decide⟩,4), (⟨19, by decide⟩,13)]⟩,
  ⟨(399/26), [(⟨2, by decide⟩,1), (⟨20, by decide⟩,13), (⟨9, by decide⟩,5), (⟨12, by decide⟩,7), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨13, by decide⟩,8), (⟨10, by decide⟩,6), (⟨5, by decide⟩,3), (⟨17, by decide⟩,11), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,12), (⟨8, by decide⟩,5), (⟨14, by decide⟩,9), (⟨11, by decide⟩,7), (⟨6, by decide⟩,4), (⟨19, by decide⟩,13), (⟨15, by decide⟩,10), (⟨4, by decide⟩,3)]⟩,
  ⟨(77/5), [(⟨2, by decide⟩,1), (⟨20, by decide⟩,13), (⟨9, by decide⟩,5), (⟨12, by decide⟩,7), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨13, by decide⟩,8), (⟨10, by decide⟩,6), (⟨5, by decide⟩,3), (⟨17, by decide⟩,11), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,12), (⟨8, by decide⟩,5), (⟨14, by decide⟩,9), (⟨11, by decide⟩,7), (⟨19, by decide⟩,13), (⟨6, by decide⟩,4), (⟨15, by decide⟩,10), (⟨4, by decide⟩,3)]⟩,
  ⟨(309/20), [(⟨20, by decide⟩,13), (⟨2, by decide⟩,1), (⟨9, by decide⟩,5), (⟨12, by decide⟩,7), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨13, by decide⟩,8), (⟨10, by decide⟩,6), (⟨17, by decide⟩,11), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,12), (⟨14, by decide⟩,9), (⟨8, by decide⟩,5), (⟨11, by decide⟩,7), (⟨19, by decide⟩,13), (⟨6, by decide⟩,4), (⟨15, by decide⟩,10), (⟨4, by decide⟩,3)]⟩,
  ⟨(1083/70), [(⟨2, by decide⟩,1), (⟨9, by decide⟩,5), (⟨12, by decide⟩,7), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨13, by decide⟩,8), (⟨10, by decide⟩,6), (⟨17, by decide⟩,11), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,12), (⟨14, by decide⟩,9), (⟨8, by decide⟩,5), (⟨11, by decide⟩,7), (⟨19, by decide⟩,13), (⟨6, by decide⟩,4), (⟨15, by decide⟩,10), (⟨4, by decide⟩,3), (⟨20, by decide⟩,14)]⟩,
  ⟨(1239/80), [(⟨2, by decide⟩,1), (⟨9, by decide⟩,5), (⟨12, by decide⟩,7), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨10, by decide⟩,6), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,12), (⟨14, by decide⟩,9), (⟨8, by decide⟩,5), (⟨11, by decide⟩,7), (⟨19, by decide⟩,13), (⟨6, by decide⟩,4), (⟨15, by decide⟩,10), (⟨4, by decide⟩,3), (⟨20, by decide⟩,14)]⟩
]
private theorem ramseyCells21Part42_checked :
    ramseyCellCheck 33 (3/10) (45/7) (1239/80) (⟨0, by decide⟩ : Fin 21) (2877/190)
      ramseyCells21Part42 = true := by decide +kernel

private def ramseyCells21Part43 : List (RamseyCell 21) := [
  ⟨(1089/70), [(⟨2, by decide⟩,1), (⟨9, by decide⟩,5), (⟨12, by decide⟩,7), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨10, by decide⟩,6), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,12), (⟨14, by decide⟩,9), (⟨8, by decide⟩,5), (⟨11, by decide⟩,7), (⟨19, by decide⟩,13), (⟨6, by decide⟩,4), (⟨15, by decide⟩,10), (⟨20, by decide⟩,14), (⟨4, by decide⟩,3)]⟩,
  ⟨(78/5), [(⟨9, by decide⟩,5), (⟨2, by decide⟩,1), (⟨12, by decide⟩,7), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨10, by decide⟩,6), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,12), (⟨14, by decide⟩,9), (⟨8, by decide⟩,5), (⟨11, by decide⟩,7), (⟨19, by decide⟩,13), (⟨6, by decide⟩,4), (⟨15, by decide⟩,10), (⟨20, by decide⟩,14), (⟨4, by decide⟩,3)]⟩,
  ⟨(469/30), [(⟨9, by decide⟩,5), (⟨12, by decide⟩,7), (⟨2, by decide⟩,1), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨10, by decide⟩,6), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,12), (⟨14, by decide⟩,9), (⟨8, by decide⟩,5), (⟨11, by decide⟩,7), (⟨19, by decide⟩,13), (⟨6, by decide⟩,4), (⟨15, by decide⟩,10), (⟨20, by decide⟩,14), (⟨4, by decide⟩,3)]⟩,
  ⟨(313/20), [(⟨12, by decide⟩,7), (⟨2, by decide⟩,1), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨10, by decide⟩,6), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,12), (⟨14, by decide⟩,9), (⟨8, by decide⟩,5), (⟨11, by decide⟩,7), (⟨19, by decide⟩,13), (⟨6, by decide⟩,4), (⟨15, by decide⟩,10), (⟨20, by decide⟩,14), (⟨4, by decide⟩,3), (⟨9, by decide⟩,6)]⟩,
  ⟨(2661/170), [(⟨2, by decide⟩,1), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨10, by decide⟩,6), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,12), (⟨14, by decide⟩,9), (⟨8, by decide⟩,5), (⟨11, by decide⟩,7), (⟨19, by decide⟩,13), (⟨6, by decide⟩,4), (⟨15, by decide⟩,10), (⟨20, by decide⟩,14), (⟨4, by decide⟩,3), (⟨9, by decide⟩,6), (⟨12, by decide⟩,8)]⟩,
  ⟨(157/10), [(⟨2, by decide⟩,1), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨10, by decide⟩,6), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨18, by decide⟩,12), (⟨1, by decide⟩,1), (⟨14, by decide⟩,9), (⟨8, by decide⟩,5), (⟨11, by decide⟩,7), (⟨19, by decide⟩,13), (⟨6, by decide⟩,4), (⟨15, by decide⟩,10), (⟨20, by decide⟩,14), (⟨4, by decide⟩,3), (⟨9, by decide⟩,6), (⟨12, by decide⟩,8)]⟩,
  ⟨(63/4), [(⟨2, by decide⟩,1), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨10, by decide⟩,6), (⟨5, by decide⟩,3), (⟨18, by decide⟩,12), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨14, by decide⟩,9), (⟨8, by decide⟩,5), (⟨11, by decide⟩,7), (⟨19, by decide⟩,13), (⟨15, by decide⟩,10), (⟨6, by decide⟩,4), (⟨20, by decide⟩,14), (⟨4, by decide⟩,3), (⟨12, by decide⟩,8), (⟨9, by decide⟩,6)]⟩,
  ⟨(552/35), [(⟨2, by decide⟩,1), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨17, by decide⟩,11), (⟨13, by decide⟩,8), (⟨10, by decide⟩,6), (⟨5, by decide⟩,3), (⟨18, by decide⟩,12), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨14, by decide⟩,9), (⟨8, by decide⟩,5), (⟨19, by decide⟩,13), (⟨11, by decide⟩,7), (⟨15, by decide⟩,10), (⟨6, by decide⟩,4), (⟨20, by decide⟩,14), (⟨4, by decide⟩,3), (⟨12, by decide⟩,8), (⟨9, by decide⟩,6)]⟩,
  ⟨(411/26), [(⟨2, by decide⟩,1), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨17, by decide⟩,11), (⟨13, by decide⟩,8), (⟨10, by decide⟩,6), (⟨5, by decide⟩,3), (⟨18, by decide⟩,12), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨14, by decide⟩,9), (⟨8, by decide⟩,5), (⟨19, by decide⟩,13), (⟨11, by decide⟩,7), (⟨15, by decide⟩,10), (⟨20, by decide⟩,14), (⟨6, by decide⟩,4), (⟨4, by decide⟩,3), (⟨12, by decide⟩,8), (⟨9, by decide⟩,6)]⟩,
  ⟨(1107/70), [(⟨2, by decide⟩,1), (⟨16, by decide⟩,10), (⟨7, by decide⟩,4), (⟨17, by decide⟩,11), (⟨13, by decide⟩,8), (⟨10, by decide⟩,6), (⟨5, by decide⟩,3), (⟨18, by decide⟩,12), (⟨3, by decide⟩,2), (⟨14, by decide⟩,9), (⟨1, by decide⟩,1), (⟨8, by decide⟩,5), (⟨19, by decide⟩,13), (⟨11, by decide⟩,7), (⟨15, by decide⟩,10), (⟨20, by decide⟩,14), (⟨6, by decide⟩,4), (⟨4, by decide⟩,3), (⟨12, by decide⟩,8), (⟨9, by decide⟩,6)]⟩
]
private theorem ramseyCells21Part43_checked :
    ramseyCellCheck 33 (3/10) (45/7) (1107/70) (⟨0, by decide⟩ : Fin 21) (1239/80)
      ramseyCells21Part43 = true := by decide +kernel

private def ramseyCells21Part44 : List (RamseyCell 21) := [
  ⟨(633/40), [(⟨16, by decide⟩,10), (⟨2, by decide⟩,1), (⟨7, by decide⟩,4), (⟨17, by decide⟩,11), (⟨13, by decide⟩,8), (⟨10, by decide⟩,6), (⟨5, by decide⟩,3), (⟨18, by decide⟩,12), (⟨3, by decide⟩,2), (⟨14, by decide⟩,9), (⟨1, by decide⟩,1), (⟨8, by decide⟩,5), (⟨19, by decide⟩,13), (⟨11, by decide⟩,7), (⟨15, by decide⟩,10), (⟨20, by decide⟩,14), (⟨6, by decide⟩,4), (⟨4, by decide⟩,3), (⟨12, by decide⟩,8), (⟨9, by decide⟩,6)]⟩,
  ⟨(159/10), [(⟨2, by decide⟩,1), (⟨7, by decide⟩,4), (⟨17, by decide⟩,11), (⟨13, by decide⟩,8), (⟨10, by decide⟩,6), (⟨5, by decide⟩,3), (⟨18, by decide⟩,12), (⟨3, by decide⟩,2), (⟨14, by decide⟩,9), (⟨1, by decide⟩,1), (⟨8, by decide⟩,5), (⟨19, by decide⟩,13), (⟨11, by decide⟩,7), (⟨15, by decide⟩,10), (⟨20, by decide⟩,14), (⟨6, by decide⟩,4), (⟨12, by decide⟩,8), (⟨4, by decide⟩,3), (⟨9, by decide⟩,6), (⟨16, by decide⟩,11)]⟩,
  ⟨(2073/130), [(⟨17, by decide⟩,11), (⟨7, by decide⟩,4), (⟨13, by decide⟩,8), (⟨10, by decide⟩,6), (⟨5, by decide⟩,3), (⟨18, by decide⟩,12), (⟨14, by decide⟩,9), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨19, by decide⟩,13), (⟨8, by decide⟩,5), (⟨11, by decide⟩,7), (⟨20, by decide⟩,14), (⟨15, by decide⟩,10), (⟨6, by decide⟩,4), (⟨12, by decide⟩,8), (⟨9, by decide⟩,6), (⟨4, by decide⟩,3), (⟨16, by decide⟩,11), (⟨2, by decide⟩,2)]⟩,
  ⟨16, [(⟨17, by decide⟩,11), (⟨7, by decide⟩,4), (⟨13, by decide⟩,8), (⟨10, by decide⟩,6), (⟨18, by decide⟩,12), (⟨5, by decide⟩,3), (⟨14, by decide⟩,9), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨19, by decide⟩,13), (⟨8, by decide⟩,5), (⟨11, by decide⟩,7), (⟨20, by decide⟩,14), (⟨15, by decide⟩,10), (⟨6, by decide⟩,4), (⟨12, by decide⟩,8), (⟨9, by decide⟩,6), (⟨4, by decide⟩,3), (⟨16, by decide⟩,11), (⟨2, by decide⟩,2)]⟩,
  ⟨(225/14), [(⟨17, by decide⟩,11), (⟨13, by decide⟩,8), (⟨7, by decide⟩,4), (⟨10, by decide⟩,6), (⟨18, by decide⟩,12), (⟨5, by decide⟩,3), (⟨14, by decide⟩,9), (⟨3, by decide⟩,2), (⟨19, by decide⟩,13), (⟨1, by decide⟩,1), (⟨8, by decide⟩,5), (⟨11, by decide⟩,7), (⟨20, by decide⟩,14), (⟨15, by decide⟩,10), (⟨6, by decide⟩,4), (⟨12, by decide⟩,8), (⟨9, by decide⟩,6), (⟨16, by decide⟩,11), (⟨4, by decide⟩,3), (⟨2, by decide⟩,2)]⟩,
  ⟨(1287/80), [(⟨17, by decide⟩,11), (⟨13, by decide⟩,8), (⟨7, by decide⟩,4), (⟨10, by decide⟩,6), (⟨18, by decide⟩,12), (⟨5, by decide⟩,3), (⟨14, by decide⟩,9), (⟨3, by decide⟩,2), (⟨19, by decide⟩,13), (⟨1, by decide⟩,1), (⟨8, by decide⟩,5), (⟨11, by decide⟩,7), (⟨20, by decide⟩,14), (⟨15, by decide⟩,10), (⟨6, by decide⟩,4), (⟨12, by decide⟩,8), (⟨16, by decide⟩,11), (⟨9, by decide⟩,6), (⟨4, by decide⟩,3), (⟨2, by decide⟩,2)]⟩,
  ⟨(1131/70), [(⟨17, by decide⟩,11), (⟨13, by decide⟩,8), (⟨7, by decide⟩,4), (⟨10, by decide⟩,6), (⟨18, by decide⟩,12), (⟨5, by decide⟩,3), (⟨14, by decide⟩,9), (⟨19, by decide⟩,13), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,5), (⟨11, by decide⟩,7), (⟨20, by decide⟩,14), (⟨15, by decide⟩,10), (⟨6, by decide⟩,4), (⟨12, by decide⟩,8), (⟨16, by decide⟩,11), (⟨9, by decide⟩,6), (⟨4, by decide⟩,3), (⟨2, by decide⟩,2)]⟩,
  ⟨(81/5), [(⟨17, by decide⟩,11), (⟨13, by decide⟩,8), (⟨7, by decide⟩,4), (⟨10, by decide⟩,6), (⟨18, by decide⟩,12), (⟨5, by decide⟩,3), (⟨14, by decide⟩,9), (⟨19, by decide⟩,13), (⟨3, by decide⟩,2), (⟨8, by decide⟩,5), (⟨1, by decide⟩,1), (⟨11, by decide⟩,7), (⟨20, by decide⟩,14), (⟨15, by decide⟩,10), (⟨6, by decide⟩,4), (⟨12, by decide⟩,8), (⟨16, by decide⟩,11), (⟨9, by decide⟩,6), (⟨4, by decide⟩,3), (⟨2, by decide⟩,2)]⟩,
  ⟨(2763/170), [(⟨17, by decide⟩,11), (⟨13, by decide⟩,8), (⟨7, by decide⟩,4), (⟨10, by decide⟩,6), (⟨18, by decide⟩,12), (⟨5, by decide⟩,3), (⟨14, by decide⟩,9), (⟨19, by decide⟩,13), (⟨3, by decide⟩,2), (⟨8, by decide⟩,5), (⟨11, by decide⟩,7), (⟨1, by decide⟩,1), (⟨20, by decide⟩,14), (⟨15, by decide⟩,10), (⟨6, by decide⟩,4), (⟨12, by decide⟩,8), (⟨16, by decide⟩,11), (⟨9, by decide⟩,6), (⟨4, by decide⟩,3), (⟨2, by decide⟩,2)]⟩,
  ⟨(3093/190), [(⟨13, by decide⟩,8), (⟨7, by decide⟩,4), (⟨10, by decide⟩,6), (⟨18, by decide⟩,12), (⟨5, by decide⟩,3), (⟨14, by decide⟩,9), (⟨19, by decide⟩,13), (⟨3, by decide⟩,2), (⟨8, by decide⟩,5), (⟨11, by decide⟩,7), (⟨1, by decide⟩,1), (⟨20, by decide⟩,14), (⟨15, by decide⟩,10), (⟨6, by decide⟩,4), (⟨12, by decide⟩,8), (⟨16, by decide⟩,11), (⟨9, by decide⟩,6), (⟨4, by decide⟩,3), (⟨2, by decide⟩,2), (⟨17, by decide⟩,12)]⟩
]
private theorem ramseyCells21Part44_checked :
    ramseyCellCheck 33 (3/10) (45/7) (3093/190) (⟨0, by decide⟩ : Fin 21) (1107/70)
      ramseyCells21Part44 = true := by decide +kernel

private def ramseyCells21Part45 : List (RamseyCell 21) := [
  ⟨(163/10), [(⟨13, by decide⟩,8), (⟨7, by decide⟩,4), (⟨10, by decide⟩,6), (⟨18, by decide⟩,12), (⟨5, by decide⟩,3), (⟨14, by decide⟩,9), (⟨19, by decide⟩,13), (⟨3, by decide⟩,2), (⟨8, by decide⟩,5), (⟨11, by decide⟩,7), (⟨20, by decide⟩,14), (⟨1, by decide⟩,1), (⟨15, by decide⟩,10), (⟨6, by decide⟩,4), (⟨12, by decide⟩,8), (⟨16, by decide⟩,11), (⟨9, by decide⟩,6), (⟨4, by decide⟩,3), (⟨2, by decide⟩,2), (⟨17, by decide⟩,12)]⟩,
  ⟨(327/20), [(⟨13, by decide⟩,8), (⟨7, by decide⟩,4), (⟨10, by decide⟩,6), (⟨18, by decide⟩,12), (⟨14, by decide⟩,9), (⟨5, by decide⟩,3), (⟨19, by decide⟩,13), (⟨3, by decide⟩,2), (⟨11, by decide⟩,7), (⟨8, by decide⟩,5), (⟨20, by decide⟩,14), (⟨1, by decide⟩,1), (⟨15, by decide⟩,10), (⟨6, by decide⟩,4), (⟨12, by decide⟩,8), (⟨16, by decide⟩,11), (⟨9, by decide⟩,6), (⟨4, by decide⟩,3), (⟨17, by decide⟩,12), (⟨2, by decide⟩,2)]⟩,
  ⟨(491/30), [(⟨13, by decide⟩,8), (⟨7, by decide⟩,4), (⟨18, by decide⟩,12), (⟨10, by decide⟩,6), (⟨14, by decide⟩,9), (⟨5, by decide⟩,3), (⟨19, by decide⟩,13), (⟨3, by decide⟩,2), (⟨11, by decide⟩,7), (⟨20, by decide⟩,14), (⟨8, by decide⟩,5), (⟨1, by decide⟩,1), (⟨15, by decide⟩,10), (⟨6, by decide⟩,4), (⟨16, by decide⟩,11), (⟨12, by decide⟩,8), (⟨9, by decide⟩,6), (⟨4, by decide⟩,3), (⟨17, by decide⟩,12), (⟨2, by decide⟩,2)]⟩,
  ⟨(573/35), [(⟨13, by decide⟩,8), (⟨7, by decide⟩,4), (⟨18, by decide⟩,12), (⟨10, by decide⟩,6), (⟨14, by decide⟩,9), (⟨5, by decide⟩,3), (⟨19, by decide⟩,13), (⟨3, by decide⟩,2), (⟨20, by decide⟩,14), (⟨11, by decide⟩,7), (⟨8, by decide⟩,5), (⟨1, by decide⟩,1), (⟨15, by decide⟩,10), (⟨6, by decide⟩,4), (⟨16, by decide⟩,11), (⟨12, by decide⟩,8), (⟨9, by decide⟩,6), (⟨4, by decide⟩,3), (⟨17, by decide⟩,12), (⟨2, by decide⟩,2)]⟩,
  ⟨(2787/170), [(⟨13, by decide⟩,8), (⟨7, by decide⟩,4), (⟨18, by decide⟩,12), (⟨10, by decide⟩,6), (⟨14, by decide⟩,9), (⟨19, by decide⟩,13), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨20, by decide⟩,14), (⟨11, by decide⟩,7), (⟨8, by decide⟩,5), (⟨1, by decide⟩,1), (⟨15, by decide⟩,10), (⟨6, by decide⟩,4), (⟨16, by decide⟩,11), (⟨12, by decide⟩,8), (⟨9, by decide⟩,6), (⟨4, by decide⟩,3), (⟨17, by decide⟩,12), (⟨2, by decide⟩,2)]⟩,
  ⟨(2133/130), [(⟨13, by decide⟩,8), (⟨7, by decide⟩,4), (⟨18, by decide⟩,12), (⟨10, by decide⟩,6), (⟨14, by decide⟩,9), (⟨19, by decide⟩,13), (⟨5, by decide⟩,3), (⟨20, by decide⟩,14), (⟨3, by decide⟩,2), (⟨11, by decide⟩,7), (⟨8, by decide⟩,5), (⟨1, by decide⟩,1), (⟨15, by decide⟩,10), (⟨6, by decide⟩,4), (⟨16, by decide⟩,11), (⟨12, by decide⟩,8), (⟨9, by decide⟩,6), (⟨4, by decide⟩,3), (⟨17, by decide⟩,12), (⟨2, by decide⟩,2)]⟩,
  ⟨(1149/70), [(⟨7, by decide⟩,4), (⟨18, by decide⟩,12), (⟨10, by decide⟩,6), (⟨14, by decide⟩,9), (⟨19, by decide⟩,13), (⟨5, by decide⟩,3), (⟨20, by decide⟩,14), (⟨3, by decide⟩,2), (⟨11, by decide⟩,7), (⟨8, by decide⟩,5), (⟨1, by decide⟩,1), (⟨15, by decide⟩,10), (⟨6, by decide⟩,4), (⟨16, by decide⟩,11), (⟨12, by decide⟩,8), (⟨9, by decide⟩,6), (⟨4, by decide⟩,3), (⟨17, by decide⟩,12), (⟨2, by decide⟩,2), (⟨13, by decide⟩,9)]⟩,
  ⟨(657/40), [(⟨7, by decide⟩,4), (⟨18, by decide⟩,12), (⟨10, by decide⟩,6), (⟨14, by decide⟩,9), (⟨19, by decide⟩,13), (⟨5, by decide⟩,3), (⟨20, by decide⟩,14), (⟨3, by decide⟩,2), (⟨11, by decide⟩,7), (⟨8, by decide⟩,5), (⟨15, by decide⟩,10), (⟨1, by decide⟩,1), (⟨6, by decide⟩,4), (⟨16, by decide⟩,11), (⟨12, by decide⟩,8), (⟨9, by decide⟩,6), (⟨4, by decide⟩,3), (⟨17, by decide⟩,12), (⟨2, by decide⟩,2), (⟨13, by decide⟩,9)]⟩,
  ⟨(33/2), [(⟨7, by decide⟩,4), (⟨18, by decide⟩,12), (⟨10, by decide⟩,6), (⟨14, by decide⟩,9), (⟨19, by decide⟩,13), (⟨5, by decide⟩,3), (⟨20, by decide⟩,14), (⟨11, by decide⟩,7), (⟨3, by decide⟩,2), (⟨8, by decide⟩,5), (⟨15, by decide⟩,10), (⟨1, by decide⟩,1), (⟨6, by decide⟩,4), (⟨16, by decide⟩,11), (⟨12, by decide⟩,8), (⟨9, by decide⟩,6), (⟨4, by decide⟩,3), (⟨17, by decide⟩,12), (⟨2, by decide⟩,2), (⟨13, by decide⟩,9)]⟩,
  ⟨(2151/130), [(⟨18, by decide⟩,12), (⟨7, by decide⟩,4), (⟨10, by decide⟩,6), (⟨19, by decide⟩,13), (⟨14, by decide⟩,9), (⟨5, by decide⟩,3), (⟨20, by decide⟩,14), (⟨11, by decide⟩,7), (⟨8, by decide⟩,5), (⟨3, by decide⟩,2), (⟨15, by decide⟩,10), (⟨1, by decide⟩,1), (⟨16, by decide⟩,11), (⟨6, by decide⟩,4), (⟨12, by decide⟩,8), (⟨9, by decide⟩,6), (⟨4, by decide⟩,3), (⟨17, by decide⟩,12), (⟨13, by decide⟩,9), (⟨2, by decide⟩,2)]⟩
]
private theorem ramseyCells21Part45_checked :
    ramseyCellCheck 33 (3/10) (45/7) (2151/130) (⟨0, by decide⟩ : Fin 21) (3093/190)
      ramseyCells21Part45 = true := by decide +kernel

private def ramseyCells21Part46 : List (RamseyCell 21) := [
  ⟨(83/5), [(⟨18, by decide⟩,12), (⟨7, by decide⟩,4), (⟨10, by decide⟩,6), (⟨19, by decide⟩,13), (⟨14, by decide⟩,9), (⟨5, by decide⟩,3), (⟨20, by decide⟩,14), (⟨11, by decide⟩,7), (⟨8, by decide⟩,5), (⟨3, by decide⟩,2), (⟨15, by decide⟩,10), (⟨1, by decide⟩,1), (⟨16, by decide⟩,11), (⟨6, by decide⟩,4), (⟨12, by decide⟩,8), (⟨9, by decide⟩,6), (⟨17, by decide⟩,12), (⟨4, by decide⟩,3), (⟨13, by decide⟩,9), (⟨2, by decide⟩,2)]⟩,
  ⟨(1167/70), [(⟨7, by decide⟩,4), (⟨10, by decide⟩,6), (⟨19, by decide⟩,13), (⟨14, by decide⟩,9), (⟨5, by decide⟩,3), (⟨20, by decide⟩,14), (⟨11, by decide⟩,7), (⟨8, by decide⟩,5), (⟨15, by decide⟩,10), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,11), (⟨12, by decide⟩,8), (⟨6, by decide⟩,4), (⟨9, by decide⟩,6), (⟨17, by decide⟩,12), (⟨4, by decide⟩,3), (⟨13, by decide⟩,9), (⟨2, by decide⟩,2), (⟨18, by decide⟩,13)]⟩,
  ⟨(267/16), [(⟨7, by decide⟩,4), (⟨10, by decide⟩,6), (⟨19, by decide⟩,13), (⟨14, by decide⟩,9), (⟨5, by decide⟩,3), (⟨20, by decide⟩,14), (⟨11, by decide⟩,7), (⟨15, by decide⟩,10), (⟨8, by decide⟩,5), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,11), (⟨12, by decide⟩,8), (⟨6, by decide⟩,4), (⟨9, by decide⟩,6), (⟨17, by decide⟩,12), (⟨4, by decide⟩,3), (⟨13, by decide⟩,9), (⟨2, by decide⟩,2), (⟨18, by decide⟩,13)]⟩,
  ⟨(167/10), [(⟨7, by decide⟩,4), (⟨10, by decide⟩,6), (⟨19, by decide⟩,13), (⟨14, by decide⟩,9), (⟨5, by decide⟩,3), (⟨20, by decide⟩,14), (⟨11, by decide⟩,7), (⟨15, by decide⟩,10), (⟨8, by decide⟩,5), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,11), (⟨12, by decide⟩,8), (⟨6, by decide⟩,4), (⟨9, by decide⟩,6), (⟨17, by decide⟩,12), (⟨4, by decide⟩,3), (⟨13, by decide⟩,9), (⟨18, by decide⟩,13), (⟨2, by decide⟩,2)]⟩,
  ⟨(1173/70), [(⟨7, by decide⟩,4), (⟨10, by decide⟩,6), (⟨19, by decide⟩,13), (⟨14, by decide⟩,9), (⟨20, by decide⟩,14), (⟨5, by decide⟩,3), (⟨11, by decide⟩,7), (⟨15, by decide⟩,10), (⟨8, by decide⟩,5), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,11), (⟨12, by decide⟩,8), (⟨6, by decide⟩,4), (⟨9, by decide⟩,6), (⟨17, by decide⟩,12), (⟨4, by decide⟩,3), (⟨13, by decide⟩,9), (⟨18, by decide⟩,13), (⟨2, by decide⟩,2)]⟩,
  ⟨(84/5), [(⟨10, by decide⟩,6), (⟨19, by decide⟩,13), (⟨14, by decide⟩,9), (⟨20, by decide⟩,14), (⟨5, by decide⟩,3), (⟨11, by decide⟩,7), (⟨15, by decide⟩,10), (⟨8, by decide⟩,5), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,11), (⟨12, by decide⟩,8), (⟨6, by decide⟩,4), (⟨9, by decide⟩,6), (⟨17, by decide⟩,12), (⟨4, by decide⟩,3), (⟨13, by decide⟩,9), (⟨18, by decide⟩,13), (⟨2, by decide⟩,2), (⟨7, by decide⟩,5)]⟩,
  ⟨(3207/190), [(⟨19, by decide⟩,13), (⟨14, by decide⟩,9), (⟨20, by decide⟩,14), (⟨5, by decide⟩,3), (⟨11, by decide⟩,7), (⟨15, by decide⟩,10), (⟨8, by decide⟩,5), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,11), (⟨12, by decide⟩,8), (⟨6, by decide⟩,4), (⟨9, by decide⟩,6), (⟨17, by decide⟩,12), (⟨4, by decide⟩,3), (⟨13, by decide⟩,9), (⟨18, by decide⟩,13), (⟨2, by decide⟩,2), (⟨7, by decide⟩,5), (⟨10, by decide⟩,7)]⟩,
  ⟨(169/10), [(⟨14, by decide⟩,9), (⟨20, by decide⟩,14), (⟨5, by decide⟩,3), (⟨11, by decide⟩,7), (⟨15, by decide⟩,10), (⟨8, by decide⟩,5), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,11), (⟨12, by decide⟩,8), (⟨6, by decide⟩,4), (⟨9, by decide⟩,6), (⟨17, by decide⟩,12), (⟨4, by decide⟩,3), (⟨13, by decide⟩,9), (⟨18, by decide⟩,13), (⟨2, by decide⟩,2), (⟨7, by decide⟩,5), (⟨10, by decide⟩,7), (⟨19, by decide⟩,14)]⟩,
  ⟨(339/20), [(⟨14, by decide⟩,9), (⟨20, by decide⟩,14), (⟨5, by decide⟩,3), (⟨11, by decide⟩,7), (⟨15, by decide⟩,10), (⟨8, by decide⟩,5), (⟨3, by decide⟩,2), (⟨16, by decide⟩,11), (⟨1, by decide⟩,1), (⟨12, by decide⟩,8), (⟨6, by decide⟩,4), (⟨9, by decide⟩,6), (⟨17, by decide⟩,12), (⟨13, by decide⟩,9), (⟨4, by decide⟩,3), (⟨18, by decide⟩,13), (⟨2, by decide⟩,2), (⟨10, by decide⟩,7), (⟨7, by decide⟩,5), (⟨19, by decide⟩,14)]⟩,
  ⟨(509/30), [(⟨14, by decide⟩,9), (⟨20, by decide⟩,14), (⟨5, by decide⟩,3), (⟨15, by decide⟩,10), (⟨11, by decide⟩,7), (⟨8, by decide⟩,5), (⟨3, by decide⟩,2), (⟨16, by decide⟩,11), (⟨1, by decide⟩,1), (⟨12, by decide⟩,8), (⟨6, by decide⟩,4), (⟨17, by decide⟩,12), (⟨9, by decide⟩,6), (⟨13, by decide⟩,9), (⟨4, by decide⟩,3), (⟨18, by decide⟩,13), (⟨2, by decide⟩,2), (⟨10, by decide⟩,7), (⟨19, by decide⟩,14), (⟨7, by decide⟩,5)]⟩
]
private theorem ramseyCells21Part46_checked :
    ramseyCellCheck 33 (3/10) (45/7) (509/30) (⟨0, by decide⟩ : Fin 21) (2151/130)
      ramseyCells21Part46 = true := by decide +kernel

private def ramseyCells21Part47 : List (RamseyCell 21) := [
  ⟨(594/35), [(⟨14, by decide⟩,9), (⟨20, by decide⟩,14), (⟨5, by decide⟩,3), (⟨15, by decide⟩,10), (⟨11, by decide⟩,7), (⟨8, by decide⟩,5), (⟨3, by decide⟩,2), (⟨16, by decide⟩,11), (⟨1, by decide⟩,1), (⟨12, by decide⟩,8), (⟨6, by decide⟩,4), (⟨17, by decide⟩,12), (⟨9, by decide⟩,6), (⟨13, by decide⟩,9), (⟨4, by decide⟩,3), (⟨18, by decide⟩,13), (⟨2, by decide⟩,2), (⟨19, by decide⟩,14), (⟨10, by decide⟩,7), (⟨7, by decide⟩,5)]⟩,
  ⟨(2889/170), [(⟨14, by decide⟩,9), (⟨20, by decide⟩,14), (⟨5, by decide⟩,3), (⟨15, by decide⟩,10), (⟨11, by decide⟩,7), (⟨8, by decide⟩,5), (⟨3, by decide⟩,2), (⟨16, by decide⟩,11), (⟨1, by decide⟩,1), (⟨12, by decide⟩,8), (⟨6, by decide⟩,4), (⟨17, by decide⟩,12), (⟨9, by decide⟩,6), (⟨13, by decide⟩,9), (⟨18, by decide⟩,13), (⟨4, by decide⟩,3), (⟨2, by decide⟩,2), (⟨19, by decide⟩,14), (⟨10, by decide⟩,7), (⟨7, by decide⟩,5)]⟩,
  ⟨(1191/70), [(⟨14, by decide⟩,9), (⟨20, by decide⟩,14), (⟨5, by decide⟩,3), (⟨15, by decide⟩,10), (⟨11, by decide⟩,7), (⟨8, by decide⟩,5), (⟨3, by decide⟩,2), (⟨16, by decide⟩,11), (⟨1, by decide⟩,1), (⟨12, by decide⟩,8), (⟨6, by decide⟩,4), (⟨17, by decide⟩,12), (⟨9, by decide⟩,6), (⟨13, by decide⟩,9), (⟨18, by decide⟩,13), (⟨4, by decide⟩,3), (⟨19, by decide⟩,14), (⟨2, by decide⟩,2), (⟨10, by decide⟩,7), (⟨7, by decide⟩,5)]⟩,
  ⟨(681/40), [(⟨20, by decide⟩,14), (⟨5, by decide⟩,3), (⟨15, by decide⟩,10), (⟨11, by decide⟩,7), (⟨8, by decide⟩,5), (⟨3, by decide⟩,2), (⟨16, by decide⟩,11), (⟨1, by decide⟩,1), (⟨12, by decide⟩,8), (⟨6, by decide⟩,4), (⟨17, by decide⟩,12), (⟨9, by decide⟩,6), (⟨13, by decide⟩,9), (⟨18, by decide⟩,13), (⟨4, by decide⟩,3), (⟨19, by decide⟩,14), (⟨2, by decide⟩,2), (⟨10, by decide⟩,7), (⟨7, by decide⟩,5), (⟨14, by decide⟩,10)]⟩,
  ⟨(171/10), [(⟨20, by decide⟩,14), (⟨5, by decide⟩,3), (⟨15, by decide⟩,10), (⟨11, by decide⟩,7), (⟨8, by decide⟩,5), (⟨3, by decide⟩,2), (⟨16, by decide⟩,11), (⟨1, by decide⟩,1), (⟨12, by decide⟩,8), (⟨6, by decide⟩,4), (⟨17, by decide⟩,12), (⟨9, by decide⟩,6), (⟨13, by decide⟩,9), (⟨18, by decide⟩,13), (⟨4, by decide⟩,3), (⟨19, by decide⟩,14), (⟨10, by decide⟩,7), (⟨2, by decide⟩,2), (⟨7, by decide⟩,5), (⟨14, by decide⟩,10)]⟩,
  ⟨(2229/130), [(⟨15, by decide⟩,10), (⟨5, by decide⟩,3), (⟨11, by decide⟩,7), (⟨8, by decide⟩,5), (⟨3, by decide⟩,2), (⟨16, by decide⟩,11), (⟨12, by decide⟩,8), (⟨1, by decide⟩,1), (⟨17, by decide⟩,12), (⟨6, by decide⟩,4), (⟨9, by decide⟩,6), (⟨18, by decide⟩,13), (⟨13, by decide⟩,9), (⟨4, by decide⟩,3), (⟨19, by decide⟩,14), (⟨10, by decide⟩,7), (⟨7, by decide⟩,5), (⟨2, by decide⟩,2), (⟨14, by decide⟩,10), (⟨20, by decide⟩,15)]⟩,
  ⟨(86/5), [(⟨15, by decide⟩,10), (⟨5, by decide⟩,3), (⟨11, by decide⟩,7), (⟨8, by decide⟩,5), (⟨16, by decide⟩,11), (⟨3, by decide⟩,2), (⟨12, by decide⟩,8), (⟨1, by decide⟩,1), (⟨17, by decide⟩,12), (⟨6, by decide⟩,4), (⟨9, by decide⟩,6), (⟨18, by decide⟩,13), (⟨13, by decide⟩,9), (⟨4, by decide⟩,3), (⟨19, by decide⟩,14), (⟨10, by decide⟩,7), (⟨7, by decide⟩,5), (⟨2, by decide⟩,2), (⟨14, by decide⟩,10), (⟨20, by decide⟩,15)]⟩,
  ⟨(517/30), [(⟨15, by decide⟩,10), (⟨11, by decide⟩,7), (⟨5, by decide⟩,3), (⟨8, by decide⟩,5), (⟨16, by decide⟩,11), (⟨3, by decide⟩,2), (⟨12, by decide⟩,8), (⟨1, by decide⟩,1), (⟨17, by decide⟩,12), (⟨6, by decide⟩,4), (⟨9, by decide⟩,6), (⟨18, by decide⟩,13), (⟨13, by decide⟩,9), (⟨4, by decide⟩,3), (⟨19, by decide⟩,14), (⟨10, by decide⟩,7), (⟨7, by decide⟩,5), (⟨14, by decide⟩,10), (⟨2, by decide⟩,2), (⟨20, by decide⟩,15)]⟩,
  ⟨(1209/70), [(⟨15, by decide⟩,10), (⟨11, by decide⟩,7), (⟨5, by decide⟩,3), (⟨8, by decide⟩,5), (⟨16, by decide⟩,11), (⟨3, by decide⟩,2), (⟨12, by decide⟩,8), (⟨1, by decide⟩,1), (⟨17, by decide⟩,12), (⟨6, by decide⟩,4), (⟨9, by decide⟩,6), (⟨18, by decide⟩,13), (⟨13, by decide⟩,9), (⟨4, by decide⟩,3), (⟨19, by decide⟩,14), (⟨10, by decide⟩,7), (⟨7, by decide⟩,5), (⟨14, by decide⟩,10), (⟨20, by decide⟩,15), (⟨2, by decide⟩,2)]⟩,
  ⟨(2247/130), [(⟨15, by decide⟩,10), (⟨11, by decide⟩,7), (⟨5, by decide⟩,3), (⟨8, by decide⟩,5), (⟨16, by decide⟩,11), (⟨3, by decide⟩,2), (⟨12, by decide⟩,8), (⟨1, by decide⟩,1), (⟨17, by decide⟩,12), (⟨6, by decide⟩,4), (⟨9, by decide⟩,6), (⟨18, by decide⟩,13), (⟨13, by decide⟩,9), (⟨4, by decide⟩,3), (⟨19, by decide⟩,14), (⟨10, by decide⟩,7), (⟨14, by decide⟩,10), (⟨7, by decide⟩,5), (⟨20, by decide⟩,15), (⟨2, by decide⟩,2)]⟩
]
private theorem ramseyCells21Part47_checked :
    ramseyCellCheck 33 (3/10) (45/7) (2247/130) (⟨0, by decide⟩ : Fin 21) (509/30)
      ramseyCells21Part47 = true := by decide +kernel

private def ramseyCells21Part48 : List (RamseyCell 21) := [
  ⟨(1383/80), [(⟨15, by decide⟩,10), (⟨11, by decide⟩,7), (⟨5, by decide⟩,3), (⟨8, by decide⟩,5), (⟨16, by decide⟩,11), (⟨3, by decide⟩,2), (⟨12, by decide⟩,8), (⟨1, by decide⟩,1), (⟨17, by decide⟩,12), (⟨6, by decide⟩,4), (⟨9, by decide⟩,6), (⟨18, by decide⟩,13), (⟨13, by decide⟩,9), (⟨4, by decide⟩,3), (⟨19, by decide⟩,14), (⟨10, by decide⟩,7), (⟨14, by decide⟩,10), (⟨20, by decide⟩,15), (⟨7, by decide⟩,5), (⟨2, by decide⟩,2)]⟩,
  ⟨(173/10), [(⟨15, by decide⟩,10), (⟨11, by decide⟩,7), (⟨5, by decide⟩,3), (⟨8, by decide⟩,5), (⟨16, by decide⟩,11), (⟨3, by decide⟩,2), (⟨12, by decide⟩,8), (⟨17, by decide⟩,12), (⟨1, by decide⟩,1), (⟨6, by decide⟩,4), (⟨9, by decide⟩,6), (⟨18, by decide⟩,13), (⟨13, by decide⟩,9), (⟨4, by decide⟩,3), (⟨19, by decide⟩,14), (⟨10, by decide⟩,7), (⟨14, by decide⟩,10), (⟨20, by decide⟩,15), (⟨7, by decide⟩,5), (⟨2, by decide⟩,2)]⟩,
  ⟨(87/5), [(⟨15, by decide⟩,10), (⟨11, by decide⟩,7), (⟨5, by decide⟩,3), (⟨8, by decide⟩,5), (⟨16, by decide⟩,11), (⟨3, by decide⟩,2), (⟨12, by decide⟩,8), (⟨17, by decide⟩,12), (⟨1, by decide⟩,1), (⟨6, by decide⟩,4), (⟨9, by decide⟩,6), (⟨18, by decide⟩,13), (⟨13, by decide⟩,9), (⟨19, by decide⟩,14), (⟨4, by decide⟩,3), (⟨10, by decide⟩,7), (⟨20, by decide⟩,15), (⟨14, by decide⟩,10), (⟨7, by decide⟩,5), (⟨2, by decide⟩,2)]⟩,
  ⟨(35/2), [(⟨15, by decide⟩,10), (⟨11, by decide⟩,7), (⟨5, by decide⟩,3), (⟨8, by decide⟩,5), (⟨16, by decide⟩,11), (⟨3, by decide⟩,2), (⟨12, by decide⟩,8), (⟨17, by decide⟩,12), (⟨1, by decide⟩,1), (⟨6, by decide⟩,4), (⟨9, by decide⟩,6), (⟨18, by decide⟩,13), (⟨13, by decide⟩,9), (⟨19, by decide⟩,14), (⟨4, by decide⟩,3), (⟨20, by decide⟩,15), (⟨10, by decide⟩,7), (⟨14, by decide⟩,10), (⟨7, by decide⟩,5), (⟨2, by decide⟩,2)]⟩,
  ⟨(351/20), [(⟨11, by decide⟩,7), (⟨5, by decide⟩,3), (⟨8, by decide⟩,5), (⟨16, by decide⟩,11), (⟨12, by decide⟩,8), (⟨3, by decide⟩,2), (⟨17, by decide⟩,12), (⟨1, by decide⟩,1), (⟨9, by decide⟩,6), (⟨6, by decide⟩,4), (⟨18, by decide⟩,13), (⟨13, by decide⟩,9), (⟨19, by decide⟩,14), (⟨4, by decide⟩,3), (⟨20, by decide⟩,15), (⟨10, by decide⟩,7), (⟨14, by decide⟩,10), (⟨7, by decide⟩,5), (⟨2, by decide⟩,2), (⟨15, by decide⟩,11)]⟩,
  ⟨(527/30), [(⟨11, by decide⟩,7), (⟨5, by decide⟩,3), (⟨16, by decide⟩,11), (⟨8, by decide⟩,5), (⟨12, by decide⟩,8), (⟨3, by decide⟩,2), (⟨17, by decide⟩,12), (⟨1, by decide⟩,1), (⟨9, by decide⟩,6), (⟨18, by decide⟩,13), (⟨6, by decide⟩,4), (⟨13, by decide⟩,9), (⟨19, by decide⟩,14), (⟨20, by decide⟩,15), (⟨4, by decide⟩,3), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨7, by decide⟩,5), (⟨2, by decide⟩,2), (⟨15, by decide⟩,11)]⟩,
  ⟨(123/7), [(⟨11, by decide⟩,7), (⟨5, by decide⟩,3), (⟨16, by decide⟩,11), (⟨8, by decide⟩,5), (⟨12, by decide⟩,8), (⟨3, by decide⟩,2), (⟨17, by decide⟩,12), (⟨1, by decide⟩,1), (⟨18, by decide⟩,13), (⟨9, by decide⟩,6), (⟨6, by decide⟩,4), (⟨13, by decide⟩,9), (⟨19, by decide⟩,14), (⟨20, by decide⟩,15), (⟨4, by decide⟩,3), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨7, by decide⟩,5), (⟨2, by decide⟩,2), (⟨15, by decide⟩,11)]⟩,
  ⟨(2991/170), [(⟨11, by decide⟩,7), (⟨5, by decide⟩,3), (⟨16, by decide⟩,11), (⟨8, by decide⟩,5), (⟨12, by decide⟩,8), (⟨17, by decide⟩,12), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,13), (⟨9, by decide⟩,6), (⟨6, by decide⟩,4), (⟨13, by decide⟩,9), (⟨19, by decide⟩,14), (⟨20, by decide⟩,15), (⟨4, by decide⟩,3), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨7, by decide⟩,5), (⟨2, by decide⟩,2), (⟨15, by decide⟩,11)]⟩,
  ⟨(141/8), [(⟨11, by decide⟩,7), (⟨5, by decide⟩,3), (⟨16, by decide⟩,11), (⟨8, by decide⟩,5), (⟨12, by decide⟩,8), (⟨17, by decide⟩,12), (⟨3, by decide⟩,2), (⟨18, by decide⟩,13), (⟨1, by decide⟩,1), (⟨9, by decide⟩,6), (⟨6, by decide⟩,4), (⟨13, by decide⟩,9), (⟨19, by decide⟩,14), (⟨20, by decide⟩,15), (⟨4, by decide⟩,3), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨7, by decide⟩,5), (⟨2, by decide⟩,2), (⟨15, by decide⟩,11)]⟩,
  ⟨(177/10), [(⟨11, by decide⟩,7), (⟨5, by decide⟩,3), (⟨16, by decide⟩,11), (⟨8, by decide⟩,5), (⟨12, by decide⟩,8), (⟨17, by decide⟩,12), (⟨3, by decide⟩,2), (⟨18, by decide⟩,13), (⟨9, by decide⟩,6), (⟨1, by decide⟩,1), (⟨6, by decide⟩,4), (⟨13, by decide⟩,9), (⟨19, by decide⟩,14), (⟨20, by decide⟩,15), (⟨4, by decide⟩,3), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨7, by decide⟩,5), (⟨2, by decide⟩,2), (⟨15, by decide⟩,11)]⟩
]
private theorem ramseyCells21Part48_checked :
    ramseyCellCheck 33 (3/10) (45/7) (177/10) (⟨0, by decide⟩ : Fin 21) (2247/130)
      ramseyCells21Part48 = true := by decide +kernel

private def ramseyCells21Part49 : List (RamseyCell 21) := [
  ⟨(2307/130), [(⟨16, by decide⟩,11), (⟨5, by decide⟩,3), (⟨8, by decide⟩,5), (⟨17, by decide⟩,12), (⟨12, by decide⟩,8), (⟨3, by decide⟩,2), (⟨18, by decide⟩,13), (⟨9, by decide⟩,6), (⟨6, by decide⟩,4), (⟨1, by decide⟩,1), (⟨13, by decide⟩,9), (⟨19, by decide⟩,14), (⟨20, by decide⟩,15), (⟨14, by decide⟩,10), (⟨4, by decide⟩,3), (⟨10, by decide⟩,7), (⟨7, by decide⟩,5), (⟨2, by decide⟩,2), (⟨15, by decide⟩,11), (⟨11, by decide⟩,8)]⟩,
  ⟨(89/5), [(⟨16, by decide⟩,11), (⟨5, by decide⟩,3), (⟨8, by decide⟩,5), (⟨17, by decide⟩,12), (⟨12, by decide⟩,8), (⟨3, by decide⟩,2), (⟨18, by decide⟩,13), (⟨9, by decide⟩,6), (⟨6, by decide⟩,4), (⟨1, by decide⟩,1), (⟨13, by decide⟩,9), (⟨19, by decide⟩,14), (⟨20, by decide⟩,15), (⟨14, by decide⟩,10), (⟨4, by decide⟩,3), (⟨10, by decide⟩,7), (⟨7, by decide⟩,5), (⟨15, by decide⟩,11), (⟨2, by decide⟩,2), (⟨11, by decide⟩,8)]⟩,
  ⟨(107/6), [(⟨16, by decide⟩,11), (⟨5, by decide⟩,3), (⟨8, by decide⟩,5), (⟨17, by decide⟩,12), (⟨12, by decide⟩,8), (⟨3, by decide⟩,2), (⟨18, by decide⟩,13), (⟨9, by decide⟩,6), (⟨6, by decide⟩,4), (⟨13, by decide⟩,9), (⟨1, by decide⟩,1), (⟨19, by decide⟩,14), (⟨20, by decide⟩,15), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨15, by decide⟩,11), (⟨2, by decide⟩,2), (⟨11, by decide⟩,8)]⟩,
  ⟨(1251/70), [(⟨16, by decide⟩,11), (⟨5, by decide⟩,3), (⟨8, by decide⟩,5), (⟨17, by decide⟩,12), (⟨12, by decide⟩,8), (⟨3, by decide⟩,2), (⟨18, by decide⟩,13), (⟨9, by decide⟩,6), (⟨6, by decide⟩,4), (⟨13, by decide⟩,9), (⟨19, by decide⟩,14), (⟨1, by decide⟩,1), (⟨20, by decide⟩,15), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨15, by decide⟩,11), (⟨2, by decide⟩,2), (⟨11, by decide⟩,8)]⟩,
  ⟨(465/26), [(⟨16, by decide⟩,11), (⟨5, by decide⟩,3), (⟨8, by decide⟩,5), (⟨17, by decide⟩,12), (⟨12, by decide⟩,8), (⟨3, by decide⟩,2), (⟨18, by decide⟩,13), (⟨9, by decide⟩,6), (⟨13, by decide⟩,9), (⟨6, by decide⟩,4), (⟨19, by decide⟩,14), (⟨1, by decide⟩,1), (⟨20, by decide⟩,15), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨15, by decide⟩,11), (⟨2, by decide⟩,2), (⟨11, by decide⟩,8)]⟩,
  ⟨(1431/80), [(⟨16, by decide⟩,11), (⟨5, by decide⟩,3), (⟨8, by decide⟩,5), (⟨17, by decide⟩,12), (⟨12, by decide⟩,8), (⟨3, by decide⟩,2), (⟨18, by decide⟩,13), (⟨9, by decide⟩,6), (⟨13, by decide⟩,9), (⟨19, by decide⟩,14), (⟨6, by decide⟩,4), (⟨1, by decide⟩,1), (⟨20, by decide⟩,15), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨15, by decide⟩,11), (⟨2, by decide⟩,2), (⟨11, by decide⟩,8)]⟩,
  ⟨(179/10), [(⟨5, by decide⟩,3), (⟨8, by decide⟩,5), (⟨17, by decide⟩,12), (⟨12, by decide⟩,8), (⟨3, by decide⟩,2), (⟨18, by decide⟩,13), (⟨9, by decide⟩,6), (⟨13, by decide⟩,9), (⟨19, by decide⟩,14), (⟨6, by decide⟩,4), (⟨1, by decide⟩,1), (⟨20, by decide⟩,15), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨15, by decide⟩,11), (⟨2, by decide⟩,2), (⟨11, by decide⟩,8), (⟨16, by decide⟩,12)]⟩,
  ⟨18, [(⟨5, by decide⟩,3), (⟨8, by decide⟩,5), (⟨17, by decide⟩,12), (⟨12, by decide⟩,8), (⟨18, by decide⟩,13), (⟨3, by decide⟩,2), (⟨9, by decide⟩,6), (⟨19, by decide⟩,14), (⟨13, by decide⟩,9), (⟨6, by decide⟩,4), (⟨1, by decide⟩,1), (⟨20, by decide⟩,15), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨15, by decide⟩,11), (⟨2, by decide⟩,2), (⟨11, by decide⟩,8), (⟨16, by decide⟩,12)]⟩,
  ⟨(3423/190), [(⟨5, by decide⟩,3), (⟨8, by decide⟩,5), (⟨17, by decide⟩,12), (⟨12, by decide⟩,8), (⟨18, by decide⟩,13), (⟨3, by decide⟩,2), (⟨19, by decide⟩,14), (⟨9, by decide⟩,6), (⟨13, by decide⟩,9), (⟨6, by decide⟩,4), (⟨1, by decide⟩,1), (⟨20, by decide⟩,15), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨15, by decide⟩,11), (⟨2, by decide⟩,2), (⟨11, by decide⟩,8), (⟨16, by decide⟩,12)]⟩,
  ⟨(181/10), [(⟨5, by decide⟩,3), (⟨8, by decide⟩,5), (⟨17, by decide⟩,12), (⟨12, by decide⟩,8), (⟨18, by decide⟩,13), (⟨3, by decide⟩,2), (⟨19, by decide⟩,14), (⟨9, by decide⟩,6), (⟨13, by decide⟩,9), (⟨6, by decide⟩,4), (⟨20, by decide⟩,15), (⟨1, by decide⟩,1), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨15, by decide⟩,11), (⟨2, by decide⟩,2), (⟨11, by decide⟩,8), (⟨16, by decide⟩,12)]⟩
]
private theorem ramseyCells21Part49_checked :
    ramseyCellCheck 33 (3/10) (45/7) (181/10) (⟨0, by decide⟩ : Fin 21) (177/10)
      ramseyCells21Part49 = true := by decide +kernel

private def ramseyCells21Part50 : List (RamseyCell 21) := [
  ⟨(1269/70), [(⟨8, by decide⟩,5), (⟨5, by decide⟩,3), (⟨17, by decide⟩,12), (⟨12, by decide⟩,8), (⟨18, by decide⟩,13), (⟨3, by decide⟩,2), (⟨19, by decide⟩,14), (⟨9, by decide⟩,6), (⟨13, by decide⟩,9), (⟨6, by decide⟩,4), (⟨20, by decide⟩,15), (⟨1, by decide⟩,1), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨15, by decide⟩,11), (⟨11, by decide⟩,8), (⟨2, by decide⟩,2), (⟨16, by decide⟩,12)]⟩,
  ⟨(363/20), [(⟨8, by decide⟩,5), (⟨5, by decide⟩,3), (⟨17, by decide⟩,12), (⟨12, by decide⟩,8), (⟨18, by decide⟩,13), (⟨3, by decide⟩,2), (⟨19, by decide⟩,14), (⟨9, by decide⟩,6), (⟨13, by decide⟩,9), (⟨20, by decide⟩,15), (⟨6, by decide⟩,4), (⟨1, by decide⟩,1), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨15, by decide⟩,11), (⟨11, by decide⟩,8), (⟨2, by decide⟩,2), (⟨16, by decide⟩,12)]⟩,
  ⟨(109/6), [(⟨8, by decide⟩,5), (⟨17, by decide⟩,12), (⟨5, by decide⟩,3), (⟨12, by decide⟩,8), (⟨18, by decide⟩,13), (⟨19, by decide⟩,14), (⟨3, by decide⟩,2), (⟨13, by decide⟩,9), (⟨9, by decide⟩,6), (⟨20, by decide⟩,15), (⟨6, by decide⟩,4), (⟨1, by decide⟩,1), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨4, by decide⟩,3), (⟨15, by decide⟩,11), (⟨7, by decide⟩,5), (⟨11, by decide⟩,8), (⟨2, by decide⟩,2), (⟨16, by decide⟩,12)]⟩,
  ⟨(636/35), [(⟨17, by decide⟩,12), (⟨8, by decide⟩,5), (⟨5, by decide⟩,3), (⟨12, by decide⟩,8), (⟨18, by decide⟩,13), (⟨19, by decide⟩,14), (⟨3, by decide⟩,2), (⟨13, by decide⟩,9), (⟨9, by decide⟩,6), (⟨20, by decide⟩,15), (⟨6, by decide⟩,4), (⟨1, by decide⟩,1), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨4, by decide⟩,3), (⟨15, by decide⟩,11), (⟨7, by decide⟩,5), (⟨11, by decide⟩,8), (⟨2, by decide⟩,2), (⟨16, by decide⟩,12)]⟩,
  ⟨(3093/170), [(⟨17, by decide⟩,12), (⟨8, by decide⟩,5), (⟨5, by decide⟩,3), (⟨12, by decide⟩,8), (⟨18, by decide⟩,13), (⟨19, by decide⟩,14), (⟨3, by decide⟩,2), (⟨13, by decide⟩,9), (⟨9, by decide⟩,6), (⟨20, by decide⟩,15), (⟨6, by decide⟩,4), (⟨1, by decide⟩,1), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨4, by decide⟩,3), (⟨15, by decide⟩,11), (⟨7, by decide⟩,5), (⟨11, by decide⟩,8), (⟨16, by decide⟩,12), (⟨2, by decide⟩,2)]⟩,
  ⟨(729/40), [(⟨8, by decide⟩,5), (⟨5, by decide⟩,3), (⟨12, by decide⟩,8), (⟨18, by decide⟩,13), (⟨19, by decide⟩,14), (⟨3, by decide⟩,2), (⟨13, by decide⟩,9), (⟨9, by decide⟩,6), (⟨20, by decide⟩,15), (⟨6, by decide⟩,4), (⟨1, by decide⟩,1), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨4, by decide⟩,3), (⟨15, by decide⟩,11), (⟨7, by decide⟩,5), (⟨11, by decide⟩,8), (⟨16, by decide⟩,12), (⟨2, by decide⟩,2), (⟨17, by decide⟩,13)]⟩,
  ⟨(183/10), [(⟨5, by decide⟩,3), (⟨12, by decide⟩,8), (⟨18, by decide⟩,13), (⟨19, by decide⟩,14), (⟨3, by decide⟩,2), (⟨13, by decide⟩,9), (⟨9, by decide⟩,6), (⟨20, by decide⟩,15), (⟨6, by decide⟩,4), (⟨1, by decide⟩,1), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨4, by decide⟩,3), (⟨15, by decide⟩,11), (⟨7, by decide⟩,5), (⟨11, by decide⟩,8), (⟨16, by decide⟩,12), (⟨2, by decide⟩,2), (⟨17, by decide⟩,13), (⟨8, by decide⟩,6)]⟩,
  ⟨(3117/170), [(⟨12, by decide⟩,8), (⟨18, by decide⟩,13), (⟨19, by decide⟩,14), (⟨13, by decide⟩,9), (⟨3, by decide⟩,2), (⟨20, by decide⟩,15), (⟨9, by decide⟩,6), (⟨6, by decide⟩,4), (⟨1, by decide⟩,1), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨15, by decide⟩,11), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨16, by decide⟩,12), (⟨11, by decide⟩,8), (⟨2, by decide⟩,2), (⟨17, by decide⟩,13), (⟨8, by decide⟩,6), (⟨5, by decide⟩,4)]⟩,
  ⟨(477/26), [(⟨12, by decide⟩,8), (⟨18, by decide⟩,13), (⟨19, by decide⟩,14), (⟨13, by decide⟩,9), (⟨20, by decide⟩,15), (⟨3, by decide⟩,2), (⟨9, by decide⟩,6), (⟨6, by decide⟩,4), (⟨1, by decide⟩,1), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨15, by decide⟩,11), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨16, by decide⟩,12), (⟨11, by decide⟩,8), (⟨2, by decide⟩,2), (⟨17, by decide⟩,13), (⟨8, by decide⟩,6), (⟨5, by decide⟩,4)]⟩,
  ⟨(1287/70), [(⟨12, by decide⟩,8), (⟨18, by decide⟩,13), (⟨19, by decide⟩,14), (⟨13, by decide⟩,9), (⟨20, by decide⟩,15), (⟨3, by decide⟩,2), (⟨9, by decide⟩,6), (⟨6, by decide⟩,4), (⟨14, by decide⟩,10), (⟨1, by decide⟩,1), (⟨10, by decide⟩,7), (⟨15, by decide⟩,11), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨16, by decide⟩,12), (⟨11, by decide⟩,8), (⟨2, by decide⟩,2), (⟨17, by decide⟩,13), (⟨8, by decide⟩,6), (⟨5, by decide⟩,4)]⟩
]
private theorem ramseyCells21Part50_checked :
    ramseyCellCheck 33 (3/10) (45/7) (1287/70) (⟨0, by decide⟩ : Fin 21) (181/10)
      ramseyCells21Part50 = true := by decide +kernel

private def ramseyCells21Part51 : List (RamseyCell 21) := [
  ⟨(92/5), [(⟨12, by decide⟩,8), (⟨18, by decide⟩,13), (⟨19, by decide⟩,14), (⟨20, by decide⟩,15), (⟨13, by decide⟩,9), (⟨3, by decide⟩,2), (⟨9, by decide⟩,6), (⟨6, by decide⟩,4), (⟨14, by decide⟩,10), (⟨1, by decide⟩,1), (⟨10, by decide⟩,7), (⟨15, by decide⟩,11), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨16, by decide⟩,12), (⟨11, by decide⟩,8), (⟨2, by decide⟩,2), (⟨17, by decide⟩,13), (⟨8, by decide⟩,6), (⟨5, by decide⟩,4)]⟩,
  ⟨(553/30), [(⟨18, by decide⟩,13), (⟨19, by decide⟩,14), (⟨20, by decide⟩,15), (⟨13, by decide⟩,9), (⟨9, by decide⟩,6), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨14, by decide⟩,10), (⟨1, by decide⟩,1), (⟨10, by decide⟩,7), (⟨15, by decide⟩,11), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨16, by decide⟩,12), (⟨11, by decide⟩,8), (⟨2, by decide⟩,2), (⟨17, by decide⟩,13), (⟨8, by decide⟩,6), (⟨5, by decide⟩,4), (⟨12, by decide⟩,9)]⟩,
  ⟨(1293/70), [(⟨19, by decide⟩,14), (⟨20, by decide⟩,15), (⟨13, by decide⟩,9), (⟨9, by decide⟩,6), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨14, by decide⟩,10), (⟨1, by decide⟩,1), (⟨10, by decide⟩,7), (⟨15, by decide⟩,11), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨16, by decide⟩,12), (⟨11, by decide⟩,8), (⟨2, by decide⟩,2), (⟨17, by decide⟩,13), (⟨8, by decide⟩,6), (⟨5, by decide⟩,4), (⟨12, by decide⟩,9), (⟨18, by decide⟩,14)]⟩,
  ⟨(2403/130), [(⟨19, by decide⟩,14), (⟨20, by decide⟩,15), (⟨13, by decide⟩,9), (⟨9, by decide⟩,6), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨14, by decide⟩,10), (⟨1, by decide⟩,1), (⟨10, by decide⟩,7), (⟨15, by decide⟩,11), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨16, by decide⟩,12), (⟨11, by decide⟩,8), (⟨2, by decide⟩,2), (⟨17, by decide⟩,13), (⟨8, by decide⟩,6), (⟨12, by decide⟩,9), (⟨5, by decide⟩,4), (⟨18, by decide⟩,14)]⟩,
  ⟨(37/2), [(⟨19, by decide⟩,14), (⟨20, by decide⟩,15), (⟨13, by decide⟩,9), (⟨9, by decide⟩,6), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨14, by decide⟩,10), (⟨1, by decide⟩,1), (⟨10, by decide⟩,7), (⟨15, by decide⟩,11), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨16, by decide⟩,12), (⟨11, by decide⟩,8), (⟨2, by decide⟩,2), (⟨17, by decide⟩,13), (⟨8, by decide⟩,6), (⟨12, by decide⟩,9), (⟨18, by decide⟩,14), (⟨5, by decide⟩,4)]⟩,
  ⟨(93/5), [(⟨19, by decide⟩,14), (⟨20, by decide⟩,15), (⟨13, by decide⟩,9), (⟨9, by decide⟩,6), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨14, by decide⟩,10), (⟨1, by decide⟩,1), (⟨10, by decide⟩,7), (⟨15, by decide⟩,11), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨16, by decide⟩,12), (⟨11, by decide⟩,8), (⟨17, by decide⟩,13), (⟨2, by decide⟩,2), (⟨8, by decide⟩,6), (⟨18, by decide⟩,14), (⟨12, by decide⟩,9), (⟨5, by decide⟩,4)]⟩,
  ⟨(3537/190), [(⟨19, by decide⟩,14), (⟨20, by decide⟩,15), (⟨13, by decide⟩,9), (⟨9, by decide⟩,6), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨14, by decide⟩,10), (⟨1, by decide⟩,1), (⟨10, by decide⟩,7), (⟨15, by decide⟩,11), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨16, by decide⟩,12), (⟨11, by decide⟩,8), (⟨17, by decide⟩,13), (⟨2, by decide⟩,2), (⟨18, by decide⟩,14), (⟨8, by decide⟩,6), (⟨12, by decide⟩,9), (⟨5, by decide⟩,4)]⟩,
  ⟨(187/10), [(⟨20, by decide⟩,15), (⟨13, by decide⟩,9), (⟨9, by decide⟩,6), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨14, by decide⟩,10), (⟨1, by decide⟩,1), (⟨10, by decide⟩,7), (⟨15, by decide⟩,11), (⟨4, by decide⟩,3), (⟨7, by decide⟩,5), (⟨16, by decide⟩,12), (⟨11, by decide⟩,8), (⟨17, by decide⟩,13), (⟨2, by decide⟩,2), (⟨18, by decide⟩,14), (⟨8, by decide⟩,6), (⟨12, by decide⟩,9), (⟨5, by decide⟩,4), (⟨19, by decide⟩,15)]⟩,
  ⟨(1311/70), [(⟨20, by decide⟩,15), (⟨13, by decide⟩,9), (⟨9, by decide⟩,6), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨1, by decide⟩,1), (⟨15, by decide⟩,11), (⟨7, by decide⟩,5), (⟨4, by decide⟩,3), (⟨16, by decide⟩,12), (⟨11, by decide⟩,8), (⟨17, by decide⟩,13), (⟨2, by decide⟩,2), (⟨18, by decide⟩,14), (⟨8, by decide⟩,6), (⟨12, by decide⟩,9), (⟨5, by decide⟩,4), (⟨19, by decide⟩,15)]⟩,
  ⟨(75/4), [(⟨20, by decide⟩,15), (⟨13, by decide⟩,9), (⟨9, by decide⟩,6), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨1, by decide⟩,1), (⟨15, by decide⟩,11), (⟨7, by decide⟩,5), (⟨4, by decide⟩,3), (⟨16, by decide⟩,12), (⟨11, by decide⟩,8), (⟨17, by decide⟩,13), (⟨2, by decide⟩,2), (⟨18, by decide⟩,14), (⟨8, by decide⟩,6), (⟨12, by decide⟩,9), (⟨19, by decide⟩,15), (⟨5, by decide⟩,4)]⟩
]
private theorem ramseyCells21Part51_checked :
    ramseyCellCheck 33 (3/10) (45/7) (75/4) (⟨0, by decide⟩ : Fin 21) (1287/70)
      ramseyCells21Part51 = true := by decide +kernel

private def ramseyCells21Part52 : List (RamseyCell 21) := [
  ⟨(563/30), [(⟨13, by decide⟩,9), (⟨9, by decide⟩,6), (⟨3, by decide⟩,2), (⟨14, by decide⟩,10), (⟨6, by decide⟩,4), (⟨10, by decide⟩,7), (⟨1, by decide⟩,1), (⟨15, by decide⟩,11), (⟨7, by decide⟩,5), (⟨16, by decide⟩,12), (⟨4, by decide⟩,3), (⟨11, by decide⟩,8), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨2, by decide⟩,2), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨19, by decide⟩,15), (⟨5, by decide⟩,4), (⟨20, by decide⟩,16)]⟩,
  ⟨(657/35), [(⟨13, by decide⟩,9), (⟨9, by decide⟩,6), (⟨3, by decide⟩,2), (⟨14, by decide⟩,10), (⟨6, by decide⟩,4), (⟨10, by decide⟩,7), (⟨1, by decide⟩,1), (⟨15, by decide⟩,11), (⟨16, by decide⟩,12), (⟨7, by decide⟩,5), (⟨4, by decide⟩,3), (⟨11, by decide⟩,8), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨2, by decide⟩,2), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨19, by decide⟩,15), (⟨5, by decide⟩,4), (⟨20, by decide⟩,16)]⟩,
  ⟨(189/10), [(⟨13, by decide⟩,9), (⟨9, by decide⟩,6), (⟨3, by decide⟩,2), (⟨14, by decide⟩,10), (⟨6, by decide⟩,4), (⟨10, by decide⟩,7), (⟨15, by decide⟩,11), (⟨1, by decide⟩,1), (⟨16, by decide⟩,12), (⟨7, by decide⟩,5), (⟨4, by decide⟩,3), (⟨11, by decide⟩,8), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨2, by decide⟩,2), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨19, by decide⟩,15), (⟨5, by decide⟩,4), (⟨20, by decide⟩,16)]⟩,
  ⟨(3219/170), [(⟨13, by decide⟩,9), (⟨9, by decide⟩,6), (⟨14, by decide⟩,10), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨15, by decide⟩,11), (⟨10, by decide⟩,7), (⟨1, by decide⟩,1), (⟨16, by decide⟩,12), (⟨7, by decide⟩,5), (⟨4, by decide⟩,3), (⟨11, by decide⟩,8), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨12, by decide⟩,9), (⟨2, by decide⟩,2), (⟨19, by decide⟩,15), (⟨8, by decide⟩,6), (⟨20, by decide⟩,16), (⟨5, by decide⟩,4)]⟩,
  ⟨(2463/130), [(⟨13, by decide⟩,9), (⟨9, by decide⟩,6), (⟨14, by decide⟩,10), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨15, by decide⟩,11), (⟨10, by decide⟩,7), (⟨1, by decide⟩,1), (⟨16, by decide⟩,12), (⟨7, by decide⟩,5), (⟨4, by decide⟩,3), (⟨11, by decide⟩,8), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨12, by decide⟩,9), (⟨19, by decide⟩,15), (⟨2, by decide⟩,2), (⟨8, by decide⟩,6), (⟨20, by decide⟩,16), (⟨5, by decide⟩,4)]⟩,
  ⟨(1329/70), [(⟨9, by decide⟩,6), (⟨14, by decide⟩,10), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨15, by decide⟩,11), (⟨10, by decide⟩,7), (⟨1, by decide⟩,1), (⟨16, by decide⟩,12), (⟨7, by decide⟩,5), (⟨4, by decide⟩,3), (⟨11, by decide⟩,8), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨12, by decide⟩,9), (⟨19, by decide⟩,15), (⟨2, by decide⟩,2), (⟨8, by decide⟩,6), (⟨20, by decide⟩,16), (⟨5, by decide⟩,4), (⟨13, by decide⟩,10)]⟩,
  ⟨19, [(⟨9, by decide⟩,6), (⟨14, by decide⟩,10), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨15, by decide⟩,11), (⟨10, by decide⟩,7), (⟨1, by decide⟩,1), (⟨16, by decide⟩,12), (⟨7, by decide⟩,5), (⟨4, by decide⟩,3), (⟨11, by decide⟩,8), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨19, by decide⟩,15), (⟨12, by decide⟩,9), (⟨2, by decide⟩,2), (⟨8, by decide⟩,6), (⟨20, by decide⟩,16), (⟨5, by decide⟩,4), (⟨13, by decide⟩,10)]⟩,
  ⟨(286/15), [(⟨9, by decide⟩,6), (⟨14, by decide⟩,10), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨15, by decide⟩,11), (⟨10, by decide⟩,7), (⟨1, by decide⟩,1), (⟨16, by decide⟩,12), (⟨7, by decide⟩,5), (⟨4, by decide⟩,3), (⟨11, by decide⟩,8), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨19, by decide⟩,15), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨2, by decide⟩,2), (⟨20, by decide⟩,16), (⟨5, by decide⟩,4), (⟨13, by decide⟩,10)]⟩,
  ⟨(267/14), [(⟨9, by decide⟩,6), (⟨14, by decide⟩,10), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨15, by decide⟩,11), (⟨10, by decide⟩,7), (⟨1, by decide⟩,1), (⟨16, by decide⟩,12), (⟨7, by decide⟩,5), (⟨4, by decide⟩,3), (⟨11, by decide⟩,8), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨19, by decide⟩,15), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨20, by decide⟩,16), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨13, by decide⟩,10)]⟩,
  ⟨(2481/130), [(⟨9, by decide⟩,6), (⟨14, by decide⟩,10), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨15, by decide⟩,11), (⟨10, by decide⟩,7), (⟨1, by decide⟩,1), (⟨16, by decide⟩,12), (⟨7, by decide⟩,5), (⟨11, by decide⟩,8), (⟨4, by decide⟩,3), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨19, by decide⟩,15), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨20, by decide⟩,16), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨13, by decide⟩,10)]⟩
]
private theorem ramseyCells21Part52_checked :
    ramseyCellCheck 33 (3/10) (45/7) (2481/130) (⟨0, by decide⟩ : Fin 21) (75/4)
      ramseyCells21Part52 = true := by decide +kernel

private def ramseyCells21Part53 : List (RamseyCell 21) := [
  ⟨(191/10), [(⟨9, by decide⟩,6), (⟨14, by decide⟩,10), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨15, by decide⟩,11), (⟨10, by decide⟩,7), (⟨1, by decide⟩,1), (⟨16, by decide⟩,12), (⟨7, by decide⟩,5), (⟨11, by decide⟩,8), (⟨17, by decide⟩,13), (⟨4, by decide⟩,3), (⟨18, by decide⟩,14), (⟨19, by decide⟩,15), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨20, by decide⟩,16), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨13, by decide⟩,10)]⟩,
  ⟨(96/5), [(⟨9, by decide⟩,6), (⟨14, by decide⟩,10), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨15, by decide⟩,11), (⟨10, by decide⟩,7), (⟨16, by decide⟩,12), (⟨1, by decide⟩,1), (⟨7, by decide⟩,5), (⟨17, by decide⟩,13), (⟨11, by decide⟩,8), (⟨4, by decide⟩,3), (⟨18, by decide⟩,14), (⟨19, by decide⟩,15), (⟨12, by decide⟩,9), (⟨20, by decide⟩,16), (⟨8, by decide⟩,6), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨13, by decide⟩,10)]⟩,
  ⟨(771/40), [(⟨9, by decide⟩,6), (⟨14, by decide⟩,10), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨15, by decide⟩,11), (⟨10, by decide⟩,7), (⟨16, by decide⟩,12), (⟨1, by decide⟩,1), (⟨17, by decide⟩,13), (⟨7, by decide⟩,5), (⟨11, by decide⟩,8), (⟨4, by decide⟩,3), (⟨18, by decide⟩,14), (⟨19, by decide⟩,15), (⟨12, by decide⟩,9), (⟨20, by decide⟩,16), (⟨8, by decide⟩,6), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨13, by decide⟩,10)]⟩,
  ⟨(193/10), [(⟨9, by decide⟩,6), (⟨14, by decide⟩,10), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨15, by decide⟩,11), (⟨10, by decide⟩,7), (⟨16, by decide⟩,12), (⟨1, by decide⟩,1), (⟨17, by decide⟩,13), (⟨7, by decide⟩,5), (⟨11, by decide⟩,8), (⟨4, by decide⟩,3), (⟨18, by decide⟩,14), (⟨19, by decide⟩,15), (⟨20, by decide⟩,16), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨13, by decide⟩,10)]⟩,
  ⟨(1353/70), [(⟨14, by decide⟩,10), (⟨6, by decide⟩,4), (⟨3, by decide⟩,2), (⟨15, by decide⟩,11), (⟨10, by decide⟩,7), (⟨16, by decide⟩,12), (⟨1, by decide⟩,1), (⟨17, by decide⟩,13), (⟨7, by decide⟩,5), (⟨11, by decide⟩,8), (⟨4, by decide⟩,3), (⟨18, by decide⟩,14), (⟨19, by decide⟩,15), (⟨20, by decide⟩,16), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨13, by decide⟩,10), (⟨9, by decide⟩,7)]⟩,
  ⟨(387/20), [(⟨14, by decide⟩,10), (⟨6, by decide⟩,4), (⟨3, by decide⟩,2), (⟨15, by decide⟩,11), (⟨10, by decide⟩,7), (⟨16, by decide⟩,12), (⟨1, by decide⟩,1), (⟨17, by decide⟩,13), (⟨7, by decide⟩,5), (⟨11, by decide⟩,8), (⟨18, by decide⟩,14), (⟨4, by decide⟩,3), (⟨19, by decide⟩,15), (⟨20, by decide⟩,16), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨13, by decide⟩,10), (⟨9, by decide⟩,7)]⟩,
  ⟨(581/30), [(⟨14, by decide⟩,10), (⟨6, by decide⟩,4), (⟨15, by decide⟩,11), (⟨3, by decide⟩,2), (⟨10, by decide⟩,7), (⟨16, by decide⟩,12), (⟨17, by decide⟩,13), (⟨1, by decide⟩,1), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨18, by decide⟩,14), (⟨4, by decide⟩,3), (⟨19, by decide⟩,15), (⟨20, by decide⟩,16), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨2, by decide⟩,2), (⟨13, by decide⟩,10), (⟨5, by decide⟩,4), (⟨9, by decide⟩,7)]⟩,
  ⟨(678/35), [(⟨14, by decide⟩,10), (⟨15, by decide⟩,11), (⟨6, by decide⟩,4), (⟨3, by decide⟩,2), (⟨10, by decide⟩,7), (⟨16, by decide⟩,12), (⟨17, by decide⟩,13), (⟨1, by decide⟩,1), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨18, by decide⟩,14), (⟨4, by decide⟩,3), (⟨19, by decide⟩,15), (⟨20, by decide⟩,16), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨2, by decide⟩,2), (⟨13, by decide⟩,10), (⟨5, by decide⟩,4), (⟨9, by decide⟩,7)]⟩,
  ⟨(39/2), [(⟨15, by decide⟩,11), (⟨6, by decide⟩,4), (⟨3, by decide⟩,2), (⟨10, by decide⟩,7), (⟨16, by decide⟩,12), (⟨17, by decide⟩,13), (⟨1, by decide⟩,1), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨18, by decide⟩,14), (⟨4, by decide⟩,3), (⟨19, by decide⟩,15), (⟨20, by decide⟩,16), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨2, by decide⟩,2), (⟨13, by decide⟩,10), (⟨5, by decide⟩,4), (⟨9, by decide⟩,7), (⟨14, by decide⟩,11)]⟩,
  ⟨(3321/170), [(⟨15, by decide⟩,11), (⟨6, by decide⟩,4), (⟨3, by decide⟩,2), (⟨10, by decide⟩,7), (⟨16, by decide⟩,12), (⟨17, by decide⟩,13), (⟨11, by decide⟩,8), (⟨1, by decide⟩,1), (⟨18, by decide⟩,14), (⟨7, by decide⟩,5), (⟨19, by decide⟩,15), (⟨4, by decide⟩,3), (⟨20, by decide⟩,16), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨13, by decide⟩,10), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨14, by decide⟩,11), (⟨9, by decide⟩,7)]⟩
]
private theorem ramseyCells21Part53_checked :
    ramseyCellCheck 33 (3/10) (45/7) (3321/170) (⟨0, by decide⟩ : Fin 21) (2481/130)
      ramseyCells21Part53 = true := by decide +kernel

private def ramseyCells21Part54 : List (RamseyCell 21) := [
  ⟨(1371/70), [(⟨15, by decide⟩,11), (⟨6, by decide⟩,4), (⟨3, by decide⟩,2), (⟨10, by decide⟩,7), (⟨16, by decide⟩,12), (⟨17, by decide⟩,13), (⟨11, by decide⟩,8), (⟨18, by decide⟩,14), (⟨1, by decide⟩,1), (⟨7, by decide⟩,5), (⟨19, by decide⟩,15), (⟨4, by decide⟩,3), (⟨20, by decide⟩,16), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨13, by decide⟩,10), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨14, by decide⟩,11), (⟨9, by decide⟩,7)]⟩,
  ⟨(98/5), [(⟨15, by decide⟩,11), (⟨6, by decide⟩,4), (⟨3, by decide⟩,2), (⟨10, by decide⟩,7), (⟨16, by decide⟩,12), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨11, by decide⟩,8), (⟨1, by decide⟩,1), (⟨7, by decide⟩,5), (⟨19, by decide⟩,15), (⟨4, by decide⟩,3), (⟨20, by decide⟩,16), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨13, by decide⟩,10), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨14, by decide⟩,11), (⟨9, by decide⟩,7)]⟩,
  ⟨(1569/80), [(⟨15, by decide⟩,11), (⟨6, by decide⟩,4), (⟨3, by decide⟩,2), (⟨10, by decide⟩,7), (⟨16, by decide⟩,12), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨1, by decide⟩,1), (⟨19, by decide⟩,15), (⟨4, by decide⟩,3), (⟨20, by decide⟩,16), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨13, by decide⟩,10), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨14, by decide⟩,11), (⟨9, by decide⟩,7)]⟩,
  ⟨(59/3), [(⟨15, by decide⟩,11), (⟨6, by decide⟩,4), (⟨3, by decide⟩,2), (⟨10, by decide⟩,7), (⟨16, by decide⟩,12), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨1, by decide⟩,1), (⟨19, by decide⟩,15), (⟨20, by decide⟩,16), (⟨4, by decide⟩,3), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨13, by decide⟩,10), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨14, by decide⟩,11), (⟨9, by decide⟩,7)]⟩,
  ⟨(1377/70), [(⟨15, by decide⟩,11), (⟨6, by decide⟩,4), (⟨3, by decide⟩,2), (⟨10, by decide⟩,7), (⟨16, by decide⟩,12), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨19, by decide⟩,15), (⟨1, by decide⟩,1), (⟨20, by decide⟩,16), (⟨4, by decide⟩,3), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨13, by decide⟩,10), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨14, by decide⟩,11), (⟨9, by decide⟩,7)]⟩,
  ⟨(2559/130), [(⟨15, by decide⟩,11), (⟨6, by decide⟩,4), (⟨10, by decide⟩,7), (⟨3, by decide⟩,2), (⟨16, by decide⟩,12), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨19, by decide⟩,15), (⟨1, by decide⟩,1), (⟨20, by decide⟩,16), (⟨4, by decide⟩,3), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨13, by decide⟩,10), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨14, by decide⟩,11), (⟨9, by decide⟩,7)]⟩,
  ⟨(197/10), [(⟨15, by decide⟩,11), (⟨6, by decide⟩,4), (⟨10, by decide⟩,7), (⟨16, by decide⟩,12), (⟨3, by decide⟩,2), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨19, by decide⟩,15), (⟨1, by decide⟩,1), (⟨20, by decide⟩,16), (⟨4, by decide⟩,3), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨13, by decide⟩,10), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨14, by decide⟩,11), (⟨9, by decide⟩,7)]⟩,
  ⟨(3753/190), [(⟨6, by decide⟩,4), (⟨16, by decide⟩,12), (⟨10, by decide⟩,7), (⟨3, by decide⟩,2), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨11, by decide⟩,8), (⟨19, by decide⟩,15), (⟨7, by decide⟩,5), (⟨1, by decide⟩,1), (⟨20, by decide⟩,16), (⟨4, by decide⟩,3), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨13, by decide⟩,10), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨14, by decide⟩,11), (⟨9, by decide⟩,7), (⟨15, by decide⟩,12)]⟩,
  ⟨(99/5), [(⟨6, by decide⟩,4), (⟨16, by decide⟩,12), (⟨10, by decide⟩,7), (⟨3, by decide⟩,2), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨11, by decide⟩,8), (⟨19, by decide⟩,15), (⟨7, by decide⟩,5), (⟨20, by decide⟩,16), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨13, by decide⟩,10), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨14, by decide⟩,11), (⟨9, by decide⟩,7), (⟨15, by decide⟩,12)]⟩,
  ⟨(2577/130), [(⟨16, by decide⟩,12), (⟨6, by decide⟩,4), (⟨10, by decide⟩,7), (⟨3, by decide⟩,2), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨11, by decide⟩,8), (⟨19, by decide⟩,15), (⟨7, by decide⟩,5), (⟨20, by decide⟩,16), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨13, by decide⟩,10), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨14, by decide⟩,11), (⟨9, by decide⟩,7), (⟨15, by decide⟩,12)]⟩
]
private theorem ramseyCells21Part54_checked :
    ramseyCellCheck 33 (3/10) (45/7) (2577/130) (⟨0, by decide⟩ : Fin 21) (3321/170)
      ramseyCells21Part54 = true := by decide +kernel

private def ramseyCells21Part55 : List (RamseyCell 21) := [
  ⟨(159/8), [(⟨16, by decide⟩,12), (⟨6, by decide⟩,4), (⟨10, by decide⟩,7), (⟨3, by decide⟩,2), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨11, by decide⟩,8), (⟨19, by decide⟩,15), (⟨20, by decide⟩,16), (⟨7, by decide⟩,5), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨13, by decide⟩,10), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨14, by decide⟩,11), (⟨9, by decide⟩,7), (⟨15, by decide⟩,12)]⟩,
  ⟨(199/10), [(⟨16, by decide⟩,12), (⟨6, by decide⟩,4), (⟨10, by decide⟩,7), (⟨3, by decide⟩,2), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨19, by decide⟩,15), (⟨11, by decide⟩,8), (⟨20, by decide⟩,16), (⟨7, by decide⟩,5), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨13, by decide⟩,10), (⟨2, by decide⟩,2), (⟨5, by decide⟩,4), (⟨14, by decide⟩,11), (⟨9, by decide⟩,7), (⟨15, by decide⟩,12)]⟩,
  ⟨(279/14), [(⟨16, by decide⟩,12), (⟨6, by decide⟩,4), (⟨10, by decide⟩,7), (⟨3, by decide⟩,2), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨19, by decide⟩,15), (⟨11, by decide⟩,8), (⟨20, by decide⟩,16), (⟨7, by decide⟩,5), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨13, by decide⟩,10), (⟨5, by decide⟩,4), (⟨2, by decide⟩,2), (⟨14, by decide⟩,11), (⟨9, by decide⟩,7), (⟨15, by decide⟩,12)]⟩,
  ⟨(399/20), [(⟨16, by decide⟩,12), (⟨6, by decide⟩,4), (⟨10, by decide⟩,7), (⟨17, by decide⟩,13), (⟨3, by decide⟩,2), (⟨18, by decide⟩,14), (⟨19, by decide⟩,15), (⟨11, by decide⟩,8), (⟨20, by decide⟩,16), (⟨7, by decide⟩,5), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨13, by decide⟩,10), (⟨5, by decide⟩,4), (⟨2, by decide⟩,2), (⟨14, by decide⟩,11), (⟨9, by decide⟩,7), (⟨15, by decide⟩,12)]⟩,
  ⟨(599/30), [(⟨10, by decide⟩,7), (⟨6, by decide⟩,4), (⟨17, by decide⟩,13), (⟨3, by decide⟩,2), (⟨18, by decide⟩,14), (⟨19, by decide⟩,15), (⟨11, by decide⟩,8), (⟨20, by decide⟩,16), (⟨7, by decide⟩,5), (⟨1, by decide⟩,1), (⟨12, by decide⟩,9), (⟨4, by decide⟩,3), (⟨8, by decide⟩,6), (⟨13, by decide⟩,10), (⟨5, by decide⟩,4), (⟨14, by decide⟩,11), (⟨2, by decide⟩,2), (⟨9, by decide⟩,7), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13)]⟩,
  ⟨(601/30), [(⟨10, by decide⟩,7), (⟨6, by decide⟩,4), (⟨17, by decide⟩,13), (⟨3, by decide⟩,2), (⟨18, by decide⟩,14), (⟨19, by decide⟩,15), (⟨11, by decide⟩,8), (⟨20, by decide⟩,16), (⟨7, by decide⟩,5), (⟨1, by decide⟩,1), (⟨12, by decide⟩,9), (⟨4, by decide⟩,3), (⟨8, by decide⟩,6), (⟨13, by decide⟩,10), (⟨14, by decide⟩,11), (⟨5, by decide⟩,4), (⟨2, by decide⟩,2), (⟨9, by decide⟩,7), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13)]⟩,
  ⟨(201/10), [(⟨10, by decide⟩,7), (⟨6, by decide⟩,4), (⟨17, by decide⟩,13), (⟨3, by decide⟩,2), (⟨18, by decide⟩,14), (⟨19, by decide⟩,15), (⟨20, by decide⟩,16), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨1, by decide⟩,1), (⟨12, by decide⟩,9), (⟨4, by decide⟩,3), (⟨8, by decide⟩,6), (⟨13, by decide⟩,10), (⟨14, by decide⟩,11), (⟨5, by decide⟩,4), (⟨2, by decide⟩,2), (⟨9, by decide⟩,7), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13)]⟩,
  ⟨(3423/170), [(⟨17, by decide⟩,13), (⟨6, by decide⟩,4), (⟨18, by decide⟩,14), (⟨3, by decide⟩,2), (⟨19, by decide⟩,15), (⟨20, by decide⟩,16), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨13, by decide⟩,10), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨5, by decide⟩,4), (⟨2, by decide⟩,2), (⟨9, by decide⟩,7), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨10, by decide⟩,8)]⟩,
  ⟨(1413/70), [(⟨6, by decide⟩,4), (⟨18, by decide⟩,14), (⟨3, by decide⟩,2), (⟨19, by decide⟩,15), (⟨20, by decide⟩,16), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨13, by decide⟩,10), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨5, by decide⟩,4), (⟨2, by decide⟩,2), (⟨9, by decide⟩,7), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨10, by decide⟩,8), (⟨17, by decide⟩,14)]⟩,
  ⟨(101/5), [(⟨6, by decide⟩,4), (⟨18, by decide⟩,14), (⟨3, by decide⟩,2), (⟨19, by decide⟩,15), (⟨20, by decide⟩,16), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨13, by decide⟩,10), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨5, by decide⟩,4), (⟨2, by decide⟩,2), (⟨9, by decide⟩,7), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨10, by decide⟩,8)]⟩
]
private theorem ramseyCells21Part55_checked :
    ramseyCellCheck 33 (3/10) (45/7) (101/5) (⟨0, by decide⟩ : Fin 21) (2577/130)
      ramseyCells21Part55 = true := by decide +kernel

private def ramseyCells21Part56 : List (RamseyCell 21) := [
  ⟨(1617/80), [(⟨18, by decide⟩,14), (⟨3, by decide⟩,2), (⟨19, by decide⟩,15), (⟨20, by decide⟩,16), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨13, by decide⟩,10), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨5, by decide⟩,4), (⟨2, by decide⟩,2), (⟨9, by decide⟩,7), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨10, by decide⟩,8), (⟨6, by decide⟩,5)]⟩,
  ⟨(304/15), [(⟨18, by decide⟩,14), (⟨19, by decide⟩,15), (⟨3, by decide⟩,2), (⟨20, by decide⟩,16), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨13, by decide⟩,10), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨5, by decide⟩,4), (⟨2, by decide⟩,2), (⟨9, by decide⟩,7), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨10, by decide⟩,8), (⟨6, by decide⟩,5)]⟩,
  ⟨(1419/70), [(⟨19, by decide⟩,15), (⟨3, by decide⟩,2), (⟨20, by decide⟩,16), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨13, by decide⟩,10), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨5, by decide⟩,4), (⟨2, by decide⟩,2), (⟨9, by decide⟩,7), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨10, by decide⟩,8), (⟨6, by decide⟩,5), (⟨18, by decide⟩,15)]⟩,
  ⟨(3447/170), [(⟨19, by decide⟩,15), (⟨3, by decide⟩,2), (⟨20, by decide⟩,16), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨13, by decide⟩,10), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨5, by decide⟩,4), (⟨9, by decide⟩,7), (⟨2, by decide⟩,2), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨10, by decide⟩,8), (⟨6, by decide⟩,5), (⟨18, by decide⟩,15)]⟩,
  ⟨(2637/130), [(⟨19, by decide⟩,15), (⟨20, by decide⟩,16), (⟨3, by decide⟩,2), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨13, by decide⟩,10), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨5, by decide⟩,4), (⟨9, by decide⟩,7), (⟨2, by decide⟩,2), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨10, by decide⟩,8), (⟨6, by decide⟩,5), (⟨18, by decide⟩,15)]⟩,
  ⟨(203/10), [(⟨19, by decide⟩,15), (⟨20, by decide⟩,16), (⟨3, by decide⟩,2), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨13, by decide⟩,10), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨5, by decide⟩,4), (⟨9, by decide⟩,7), (⟨15, by decide⟩,12), (⟨2, by decide⟩,2), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨10, by decide⟩,8), (⟨6, by decide⟩,5), (⟨18, by decide⟩,15)]⟩,
  ⟨(3867/190), [(⟨19, by decide⟩,15), (⟨20, by decide⟩,16), (⟨3, by decide⟩,2), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨13, by decide⟩,10), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨5, by decide⟩,4), (⟨15, by decide⟩,12), (⟨9, by decide⟩,7), (⟨2, by decide⟩,2), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨10, by decide⟩,8), (⟨18, by decide⟩,15), (⟨6, by decide⟩,5)]⟩,
  ⟨(102/5), [(⟨20, by decide⟩,16), (⟨3, by decide⟩,2), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨13, by decide⟩,10), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨5, by decide⟩,4), (⟨15, by decide⟩,12), (⟨9, by decide⟩,7), (⟨2, by decide⟩,2), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨10, by decide⟩,8), (⟨18, by decide⟩,15), (⟨6, by decide⟩,5), (⟨19, by decide⟩,16)]⟩,
  ⟨(531/26), [(⟨3, by decide⟩,2), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨13, by decide⟩,10), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨5, by decide⟩,4), (⟨9, by decide⟩,7), (⟨2, by decide⟩,2), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨10, by decide⟩,8), (⟨18, by decide⟩,15), (⟨6, by decide⟩,5), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17)]⟩,
  ⟨(819/40), [(⟨3, by decide⟩,2), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨13, by decide⟩,10), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨5, by decide⟩,4), (⟨9, by decide⟩,7), (⟨2, by decide⟩,2), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨10, by decide⟩,8), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨6, by decide⟩,5), (⟨20, by decide⟩,17)]⟩
]
private theorem ramseyCells21Part56_checked :
    ramseyCellCheck 33 (3/10) (45/7) (819/40) (⟨0, by decide⟩ : Fin 21) (101/5)
      ramseyCells21Part56 = true := by decide +kernel

private def ramseyCells21Part57 : List (RamseyCell 21) := [
  ⟨(717/35), [(⟨3, by decide⟩,2), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨13, by decide⟩,10), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨5, by decide⟩,4), (⟨9, by decide⟩,7), (⟨2, by decide⟩,2), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨18, by decide⟩,15), (⟨10, by decide⟩,8), (⟨19, by decide⟩,16), (⟨6, by decide⟩,5), (⟨20, by decide⟩,17)]⟩,
  ⟨(41/2), [(⟨3, by decide⟩,2), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨13, by decide⟩,10), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨5, by decide⟩,4), (⟨9, by decide⟩,7), (⟨2, by decide⟩,2), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨18, by decide⟩,15), (⟨10, by decide⟩,8), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17), (⟨6, by decide⟩,5)]⟩,
  ⟨(1437/70), [(⟨3, by decide⟩,2), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨4, by decide⟩,3), (⟨1, by decide⟩,1), (⟨13, by decide⟩,10), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨5, by decide⟩,4), (⟨9, by decide⟩,7), (⟨2, by decide⟩,2), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨18, by decide⟩,15), (⟨10, by decide⟩,8), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17), (⟨6, by decide⟩,5)]⟩,
  ⟨(411/20), [(⟨3, by decide⟩,2), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨4, by decide⟩,3), (⟨1, by decide⟩,1), (⟨13, by decide⟩,10), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨5, by decide⟩,4), (⟨9, by decide⟩,7), (⟨16, by decide⟩,13), (⟨2, by decide⟩,2), (⟨17, by decide⟩,14), (⟨18, by decide⟩,15), (⟨10, by decide⟩,8), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17), (⟨6, by decide⟩,5)]⟩,
  ⟨(617/30), [(⟨11, by decide⟩,8), (⟨3, by decide⟩,2), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨4, by decide⟩,3), (⟨13, by decide⟩,10), (⟨1, by decide⟩,1), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨16, by decide⟩,13), (⟨2, by decide⟩,2), (⟨17, by decide⟩,14), (⟨18, by decide⟩,15), (⟨10, by decide⟩,8), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17), (⟨6, by decide⟩,5)]⟩,
  ⟨(619/30), [(⟨11, by decide⟩,8), (⟨3, by decide⟩,2), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨13, by decide⟩,10), (⟨4, by decide⟩,3), (⟨1, by decide⟩,1), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨16, by decide⟩,13), (⟨2, by decide⟩,2), (⟨17, by decide⟩,14), (⟨18, by decide⟩,15), (⟨10, by decide⟩,8), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17), (⟨6, by decide⟩,5)]⟩,
  ⟨(207/10), [(⟨11, by decide⟩,8), (⟨3, by decide⟩,2), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨13, by decide⟩,10), (⟨4, by decide⟩,3), (⟨1, by decide⟩,1), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨16, by decide⟩,13), (⟨2, by decide⟩,2), (⟨17, by decide⟩,14), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨10, by decide⟩,8), (⟨20, by decide⟩,17), (⟨6, by decide⟩,5)]⟩,
  ⟨(291/14), [(⟨3, by decide⟩,2), (⟨12, by decide⟩,9), (⟨7, by decide⟩,5), (⟨13, by decide⟩,10), (⟨4, by decide⟩,3), (⟨1, by decide⟩,1), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨9, by decide⟩,7), (⟨16, by decide⟩,13), (⟨5, by decide⟩,4), (⟨17, by decide⟩,14), (⟨2, by decide⟩,2), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17), (⟨10, by decide⟩,8), (⟨6, by decide⟩,5), (⟨11, by decide⟩,9)]⟩,
  ⟨(333/16), [(⟨3, by decide⟩,2), (⟨12, by decide⟩,9), (⟨7, by decide⟩,5), (⟨13, by decide⟩,10), (⟨4, by decide⟩,3), (⟨1, by decide⟩,1), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨17, by decide⟩,14), (⟨2, by decide⟩,2), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17), (⟨10, by decide⟩,8), (⟨6, by decide⟩,5), (⟨11, by decide⟩,9)]⟩,
  ⟨(1461/70), [(⟨3, by decide⟩,2), (⟨12, by decide⟩,9), (⟨7, by decide⟩,5), (⟨13, by decide⟩,10), (⟨4, by decide⟩,3), (⟨1, by decide⟩,1), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨17, by decide⟩,14), (⟨18, by decide⟩,15), (⟨2, by decide⟩,2), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17), (⟨10, by decide⟩,8), (⟨6, by decide⟩,5), (⟨11, by decide⟩,9)]⟩
]
private theorem ramseyCells21Part57_checked :
    ramseyCellCheck 33 (3/10) (45/7) (1461/70) (⟨0, by decide⟩ : Fin 21) (819/40)
      ramseyCells21Part57 = true := by decide +kernel

private def ramseyCells21Part58 : List (RamseyCell 21) := [
  ⟨(3549/170), [(⟨3, by decide⟩,2), (⟨12, by decide⟩,9), (⟨7, by decide⟩,5), (⟨13, by decide⟩,10), (⟨4, by decide⟩,3), (⟨8, by decide⟩,6), (⟨1, by decide⟩,1), (⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨17, by decide⟩,14), (⟨18, by decide⟩,15), (⟨2, by decide⟩,2), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17), (⟨10, by decide⟩,8), (⟨6, by decide⟩,5), (⟨11, by decide⟩,9)]⟩,
  ⟨(543/26), [(⟨3, by decide⟩,2), (⟨12, by decide⟩,9), (⟨7, by decide⟩,5), (⟨13, by decide⟩,10), (⟨4, by decide⟩,3), (⟨8, by decide⟩,6), (⟨1, by decide⟩,1), (⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨17, by decide⟩,14), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨2, by decide⟩,2), (⟨20, by decide⟩,17), (⟨10, by decide⟩,8), (⟨6, by decide⟩,5), (⟨11, by decide⟩,9)]⟩,
  ⟨(209/10), [(⟨3, by decide⟩,2), (⟨12, by decide⟩,9), (⟨7, by decide⟩,5), (⟨13, by decide⟩,10), (⟨4, by decide⟩,3), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨1, by decide⟩,1), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨17, by decide⟩,14), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨2, by decide⟩,2), (⟨20, by decide⟩,17), (⟨10, by decide⟩,8), (⟨6, by decide⟩,5), (⟨11, by decide⟩,9)]⟩,
  ⟨21, [(⟨3, by decide⟩,2), (⟨12, by decide⟩,9), (⟨7, by decide⟩,5), (⟨13, by decide⟩,10), (⟨4, by decide⟩,3), (⟨14, by decide⟩,11), (⟨8, by decide⟩,6), (⟨1, by decide⟩,1), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨9, by decide⟩,7), (⟨17, by decide⟩,14), (⟨5, by decide⟩,4), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17), (⟨2, by decide⟩,2), (⟨10, by decide⟩,8), (⟨6, by decide⟩,5), (⟨11, by decide⟩,9)]⟩,
  ⟨(2733/130), [(⟨3, by decide⟩,2), (⟨12, by decide⟩,9), (⟨7, by decide⟩,5), (⟨13, by decide⟩,10), (⟨14, by decide⟩,11), (⟨4, by decide⟩,3), (⟨8, by decide⟩,6), (⟨1, by decide⟩,1), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨9, by decide⟩,7), (⟨17, by decide⟩,14), (⟨5, by decide⟩,4), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17), (⟨2, by decide⟩,2), (⟨10, by decide⟩,8), (⟨6, by decide⟩,5), (⟨11, by decide⟩,9)]⟩,
  ⟨(843/40), [(⟨3, by decide⟩,2), (⟨12, by decide⟩,9), (⟨7, by decide⟩,5), (⟨13, by decide⟩,10), (⟨14, by decide⟩,11), (⟨4, by decide⟩,3), (⟨8, by decide⟩,6), (⟨1, by decide⟩,1), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨9, by decide⟩,7), (⟨17, by decide⟩,14), (⟨18, by decide⟩,15), (⟨5, by decide⟩,4), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17), (⟨2, by decide⟩,2), (⟨10, by decide⟩,8), (⟨6, by decide⟩,5), (⟨11, by decide⟩,9)]⟩,
  ⟨(738/35), [(⟨3, by decide⟩,2), (⟨12, by decide⟩,9), (⟨7, by decide⟩,5), (⟨13, by decide⟩,10), (⟨14, by decide⟩,11), (⟨4, by decide⟩,3), (⟨8, by decide⟩,6), (⟨1, by decide⟩,1), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨9, by decide⟩,7), (⟨18, by decide⟩,15), (⟨5, by decide⟩,4), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17), (⟨2, by decide⟩,2), (⟨10, by decide⟩,8), (⟨6, by decide⟩,5), (⟨11, by decide⟩,9)]⟩,
  ⟨(211/10), [(⟨3, by decide⟩,2), (⟨12, by decide⟩,9), (⟨7, by decide⟩,5), (⟨13, by decide⟩,10), (⟨14, by decide⟩,11), (⟨4, by decide⟩,3), (⟨8, by decide⟩,6), (⟨1, by decide⟩,1), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨9, by decide⟩,7), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨5, by decide⟩,4), (⟨20, by decide⟩,17), (⟨2, by decide⟩,2), (⟨10, by decide⟩,8), (⟨6, by decide⟩,5), (⟨11, by decide⟩,9)]⟩,
  ⟨(1479/70), [(⟨12, by decide⟩,9), (⟨7, by decide⟩,5), (⟨13, by decide⟩,10), (⟨14, by decide⟩,11), (⟨4, by decide⟩,3), (⟨8, by decide⟩,6), (⟨1, by decide⟩,1), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨9, by decide⟩,7), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17), (⟨5, by decide⟩,4), (⟨2, by decide⟩,2), (⟨10, by decide⟩,8), (⟨6, by decide⟩,5), (⟨11, by decide⟩,9), (⟨3, by decide⟩,3)]⟩,
  ⟨(423/20), [(⟨12, by decide⟩,9), (⟨7, by decide⟩,5), (⟨13, by decide⟩,10), (⟨14, by decide⟩,11), (⟨4, by decide⟩,3), (⟨8, by decide⟩,6), (⟨15, by decide⟩,12), (⟨1, by decide⟩,1), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨9, by decide⟩,7), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17), (⟨5, by decide⟩,4), (⟨2, by decide⟩,2), (⟨10, by decide⟩,8), (⟨6, by decide⟩,5), (⟨11, by decide⟩,9), (⟨3, by decide⟩,3)]⟩
]
private theorem ramseyCells21Part58_checked :
    ramseyCellCheck 33 (3/10) (45/7) (423/20) (⟨0, by decide⟩ : Fin 21) (1461/70)
      ramseyCells21Part58 = true := by decide +kernel

private def ramseyCells21Part59 : List (RamseyCell 21) := [
  ⟨(127/6), [(⟨7, by decide⟩,5), (⟨13, by decide⟩,10), (⟨14, by decide⟩,11), (⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨15, by decide⟩,12), (⟨1, by decide⟩,1), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨9, by decide⟩,7), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨2, by decide⟩,2), (⟨6, by decide⟩,5), (⟨11, by decide⟩,9), (⟨3, by decide⟩,3), (⟨12, by decide⟩,10)]⟩,
  ⟨(637/30), [(⟨7, by decide⟩,5), (⟨13, by decide⟩,10), (⟨14, by decide⟩,11), (⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨15, by decide⟩,12), (⟨1, by decide⟩,1), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨9, by decide⟩,7), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨2, by decide⟩,2), (⟨6, by decide⟩,5), (⟨11, by decide⟩,9), (⟨12, by decide⟩,10), (⟨3, by decide⟩,3)]⟩,
  ⟨(213/10), [(⟨7, by decide⟩,5), (⟨13, by decide⟩,10), (⟨14, by decide⟩,11), (⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨15, by decide⟩,12), (⟨1, by decide⟩,1), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨18, by decide⟩,15), (⟨9, by decide⟩,7), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨2, by decide⟩,2), (⟨6, by decide⟩,5), (⟨11, by decide⟩,9), (⟨12, by decide⟩,10), (⟨3, by decide⟩,3)]⟩,
  ⟨(1497/70), [(⟨7, by decide⟩,5), (⟨13, by decide⟩,10), (⟨14, by decide⟩,11), (⟨8, by decide⟩,6), (⟨15, by decide⟩,12), (⟨4, by decide⟩,3), (⟨16, by decide⟩,13), (⟨1, by decide⟩,1), (⟨17, by decide⟩,14), (⟨18, by decide⟩,15), (⟨20, by decide⟩,17), (⟨19, by decide⟩,16), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨2, by decide⟩,2), (⟨11, by decide⟩,9), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨3, by decide⟩,3)]⟩,
  ⟨(1713/80), [(⟨7, by decide⟩,5), (⟨13, by decide⟩,10), (⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨16, by decide⟩,13), (⟨1, by decide⟩,1), (⟨17, by decide⟩,14), (⟨18, by decide⟩,15), (⟨20, by decide⟩,17), (⟨19, by decide⟩,16), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨2, by decide⟩,2), (⟨11, by decide⟩,9), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨3, by decide⟩,3)]⟩,
  ⟨(1503/70), [(⟨7, by decide⟩,5), (⟨13, by decide⟩,10), (⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨1, by decide⟩,1), (⟨18, by decide⟩,15), (⟨20, by decide⟩,17), (⟨19, by decide⟩,16), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨2, by decide⟩,2), (⟨11, by decide⟩,9), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨3, by decide⟩,3)]⟩,
  ⟨(3651/170), [(⟨13, by decide⟩,10), (⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨1, by decide⟩,1), (⟨18, by decide⟩,15), (⟨20, by decide⟩,17), (⟨19, by decide⟩,16), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨2, by decide⟩,2), (⟨11, by decide⟩,9), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨3, by decide⟩,3), (⟨7, by decide⟩,6)]⟩,
  ⟨(2793/130), [(⟨13, by decide⟩,10), (⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨18, by decide⟩,15), (⟨1, by decide⟩,1), (⟨20, by decide⟩,17), (⟨19, by decide⟩,16), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨2, by decide⟩,2), (⟨11, by decide⟩,9), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨3, by decide⟩,3), (⟨7, by decide⟩,6)]⟩,
  ⟨(4083/190), [(⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨18, by decide⟩,15), (⟨1, by decide⟩,1), (⟨20, by decide⟩,17), (⟨19, by decide⟩,16), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨2, by decide⟩,2), (⟨11, by decide⟩,9), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨3, by decide⟩,3), (⟨7, by decide⟩,6), (⟨13, by decide⟩,11)]⟩,
  ⟨(43/2), [(⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨18, by decide⟩,15), (⟨20, by decide⟩,17), (⟨1, by decide⟩,1), (⟨19, by decide⟩,16), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨2, by decide⟩,2), (⟨11, by decide⟩,9), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨3, by decide⟩,3), (⟨7, by decide⟩,6), (⟨13, by decide⟩,11)]⟩
]
private theorem ramseyCells21Part59_checked :
    ramseyCellCheck 33 (3/10) (45/7) (43/2) (⟨0, by decide⟩ : Fin 21) (423/20)
      ramseyCells21Part59 = true := by decide +kernel

private def ramseyCells21Part60 : List (RamseyCell 21) := [
  ⟨(108/5), [(⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨8, by decide⟩,6), (⟨16, by decide⟩,13), (⟨4, by decide⟩,3), (⟨17, by decide⟩,14), (⟨18, by decide⟩,15), (⟨20, by decide⟩,17), (⟨19, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨2, by decide⟩,2), (⟨11, by decide⟩,9), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨3, by decide⟩,3), (⟨13, by decide⟩,11), (⟨7, by decide⟩,6)]⟩,
  ⟨(2811/130), [(⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨8, by decide⟩,6), (⟨16, by decide⟩,13), (⟨4, by decide⟩,3), (⟨17, by decide⟩,14), (⟨20, by decide⟩,17), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨2, by decide⟩,2), (⟨11, by decide⟩,9), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨3, by decide⟩,3), (⟨7, by decide⟩,6)]⟩,
  ⟨(867/40), [(⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨8, by decide⟩,6), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨4, by decide⟩,3), (⟨20, by decide⟩,17), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨2, by decide⟩,2), (⟨11, by decide⟩,9), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨3, by decide⟩,3), (⟨7, by decide⟩,6)]⟩,
  ⟨(759/35), [(⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨8, by decide⟩,6), (⟨17, by decide⟩,14), (⟨20, by decide⟩,17), (⟨4, by decide⟩,3), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨2, by decide⟩,2), (⟨11, by decide⟩,9), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨3, by decide⟩,3), (⟨7, by decide⟩,6)]⟩,
  ⟨(217/10), [(⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨8, by decide⟩,6), (⟨17, by decide⟩,14), (⟨20, by decide⟩,17), (⟨18, by decide⟩,15), (⟨4, by decide⟩,3), (⟨19, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨2, by decide⟩,2), (⟨11, by decide⟩,9), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨3, by decide⟩,3), (⟨7, by decide⟩,6)]⟩,
  ⟨(1521/70), [(⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨8, by decide⟩,6), (⟨17, by decide⟩,14), (⟨20, by decide⟩,17), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨4, by decide⟩,3), (⟨1, by decide⟩,1), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨2, by decide⟩,2), (⟨11, by decide⟩,9), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨3, by decide⟩,3), (⟨7, by decide⟩,6)]⟩,
  ⟨(87/4), [(⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨8, by decide⟩,6), (⟨17, by decide⟩,14), (⟨20, by decide⟩,17), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨4, by decide⟩,3), (⟨1, by decide⟩,1), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨2, by decide⟩,2), (⟨11, by decide⟩,9), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨3, by decide⟩,3), (⟨7, by decide⟩,6), (⟨14, by decide⟩,12)]⟩,
  ⟨(653/30), [(⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨8, by decide⟩,6), (⟨17, by decide⟩,14), (⟨20, by decide⟩,17), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨2, by decide⟩,2), (⟨11, by decide⟩,9), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨14, by decide⟩,12)]⟩,
  ⟨(131/6), [(⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨8, by decide⟩,6), (⟨17, by decide⟩,14), (⟨20, by decide⟩,17), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨11, by decide⟩,9), (⟨2, by decide⟩,2), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨14, by decide⟩,12)]⟩,
  ⟨(437/20), [(⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨8, by decide⟩,6), (⟨20, by decide⟩,17), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨11, by decide⟩,9), (⟨2, by decide⟩,2), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨14, by decide⟩,12)]⟩
]
private theorem ramseyCells21Part60_checked :
    ramseyCellCheck 33 (3/10) (45/7) (437/20) (⟨0, by decide⟩ : Fin 21) (43/2)
      ramseyCells21Part60 = true := by decide +kernel

private def ramseyCells21Part61 : List (RamseyCell 21) := [
  ⟨(219/10), [(⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨20, by decide⟩,17), (⟨8, by decide⟩,6), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨11, by decide⟩,9), (⟨2, by decide⟩,2), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨14, by decide⟩,12)]⟩,
  ⟨(1539/70), [(⟨16, by decide⟩,13), (⟨20, by decide⟩,17), (⟨17, by decide⟩,14), (⟨19, by decide⟩,16), (⟨18, by decide⟩,15), (⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨1, by decide⟩,1), (⟨10, by decide⟩,8), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨2, by decide⟩,2), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨7, by decide⟩,6), (⟨14, by decide⟩,12), (⟨3, by decide⟩,3), (⟨15, by decide⟩,13)]⟩,
  ⟨(1761/80), [(⟨16, by decide⟩,13), (⟨20, by decide⟩,17), (⟨17, by decide⟩,14), (⟨19, by decide⟩,16), (⟨18, by decide⟩,15), (⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨1, by decide⟩,1), (⟨10, by decide⟩,8), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨2, by decide⟩,2), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨14, by decide⟩,12), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨15, by decide⟩,13)]⟩,
  ⟨(441/20), [(⟨20, by decide⟩,17), (⟨17, by decide⟩,14), (⟨19, by decide⟩,16), (⟨18, by decide⟩,15), (⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨1, by decide⟩,1), (⟨10, by decide⟩,8), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨2, by decide⟩,2), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨14, by decide⟩,12), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨15, by decide⟩,13), (⟨16, by decide⟩,14)]⟩,
  ⟨(3753/170), [(⟨17, by decide⟩,14), (⟨19, by decide⟩,16), (⟨18, by decide⟩,15), (⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨1, by decide⟩,1), (⟨10, by decide⟩,8), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨2, by decide⟩,2), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨14, by decide⟩,12), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨15, by decide⟩,13), (⟨16, by decide⟩,14), (⟨20, by decide⟩,18)]⟩,
  ⟨(4197/190), [(⟨19, by decide⟩,16), (⟨18, by decide⟩,15), (⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨1, by decide⟩,1), (⟨10, by decide⟩,8), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨2, by decide⟩,2), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨14, by decide⟩,12), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨15, by decide⟩,13), (⟨16, by decide⟩,14), (⟨20, by decide⟩,18), (⟨17, by decide⟩,15)]⟩,
  ⟨(221/10), [(⟨18, by decide⟩,15), (⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨1, by decide⟩,1), (⟨10, by decide⟩,8), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨2, by decide⟩,2), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨14, by decide⟩,12), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨15, by decide⟩,13), (⟨16, by decide⟩,14), (⟨20, by decide⟩,18), (⟨17, by decide⟩,15), (⟨19, by decide⟩,17)]⟩,
  ⟨(111/5), [(⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨1, by decide⟩,1), (⟨10, by decide⟩,8), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨2, by decide⟩,2), (⟨12, by decide⟩,10), (⟨6, by decide⟩,5), (⟨13, by decide⟩,11), (⟨14, by decide⟩,12), (⟨7, by decide⟩,6), (⟨15, by decide⟩,13), (⟨3, by decide⟩,3), (⟨16, by decide⟩,14), (⟨20, by decide⟩,18), (⟨17, by decide⟩,15), (⟨19, by decide⟩,17), (⟨18, by decide⟩,16)]⟩,
  ⟨(3777/170), [(⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨1, by decide⟩,1), (⟨10, by decide⟩,8), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨12, by decide⟩,10), (⟨2, by decide⟩,2), (⟨6, by decide⟩,5), (⟨13, by decide⟩,11), (⟨14, by decide⟩,12), (⟨7, by decide⟩,6), (⟨15, by decide⟩,13), (⟨3, by decide⟩,3), (⟨20, by decide⟩,18), (⟨16, by decide⟩,14), (⟨19, by decide⟩,17), (⟨17, by decide⟩,15), (⟨18, by decide⟩,16)]⟩,
  ⟨(2889/130), [(⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨1, by decide⟩,1), (⟨10, by decide⟩,8), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨12, by decide⟩,10), (⟨2, by decide⟩,2), (⟨6, by decide⟩,5), (⟨13, by decide⟩,11), (⟨14, by decide⟩,12), (⟨7, by decide⟩,6), (⟨15, by decide⟩,13), (⟨20, by decide⟩,18), (⟨3, by decide⟩,3), (⟨16, by decide⟩,14), (⟨19, by decide⟩,17), (⟨17, by decide⟩,15), (⟨18, by decide⟩,16)]⟩
]
private theorem ramseyCells21Part61_checked :
    ramseyCellCheck 33 (3/10) (45/7) (2889/130) (⟨0, by decide⟩ : Fin 21) (437/20)
      ramseyCells21Part61 = true := by decide +kernel

private def ramseyCells21Part62 : List (RamseyCell 21) := [
  ⟨(891/40), [(⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨1, by decide⟩,1), (⟨10, by decide⟩,8), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨12, by decide⟩,10), (⟨2, by decide⟩,2), (⟨6, by decide⟩,5), (⟨13, by decide⟩,11), (⟨14, by decide⟩,12), (⟨7, by decide⟩,6), (⟨15, by decide⟩,13), (⟨20, by decide⟩,18), (⟨16, by decide⟩,14), (⟨3, by decide⟩,3), (⟨19, by decide⟩,17), (⟨17, by decide⟩,15), (⟨18, by decide⟩,16)]⟩,
  ⟨(156/7), [(⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨1, by decide⟩,1), (⟨10, by decide⟩,8), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨12, by decide⟩,10), (⟨2, by decide⟩,2), (⟨6, by decide⟩,5), (⟨13, by decide⟩,11), (⟨14, by decide⟩,12), (⟨15, by decide⟩,13), (⟨7, by decide⟩,6), (⟨20, by decide⟩,18), (⟨16, by decide⟩,14), (⟨19, by decide⟩,17), (⟨3, by decide⟩,3), (⟨17, by decide⟩,15), (⟨18, by decide⟩,16)]⟩,
  ⟨(223/10), [(⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨1, by decide⟩,1), (⟨10, by decide⟩,8), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨12, by decide⟩,10), (⟨2, by decide⟩,2), (⟨6, by decide⟩,5), (⟨13, by decide⟩,11), (⟨14, by decide⟩,12), (⟨15, by decide⟩,13), (⟨7, by decide⟩,6), (⟨20, by decide⟩,18), (⟨16, by decide⟩,14), (⟨19, by decide⟩,17), (⟨17, by decide⟩,15), (⟨3, by decide⟩,3), (⟨18, by decide⟩,16)]⟩,
  ⟨(447/20), [(⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨1, by decide⟩,1), (⟨10, by decide⟩,8), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨12, by decide⟩,10), (⟨2, by decide⟩,2), (⟨6, by decide⟩,5), (⟨13, by decide⟩,11), (⟨14, by decide⟩,12), (⟨15, by decide⟩,13), (⟨7, by decide⟩,6), (⟨20, by decide⟩,18), (⟨16, by decide⟩,14), (⟨19, by decide⟩,17), (⟨17, by decide⟩,15), (⟨18, by decide⟩,16), (⟨3, by decide⟩,3)]⟩,
  ⟨(2907/130), [(⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨1, by decide⟩,1), (⟨10, by decide⟩,8), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨12, by decide⟩,10), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨13, by decide⟩,11), (⟨14, by decide⟩,12), (⟨15, by decide⟩,13), (⟨7, by decide⟩,6), (⟨20, by decide⟩,18), (⟨16, by decide⟩,14), (⟨19, by decide⟩,17), (⟨17, by decide⟩,15), (⟨18, by decide⟩,16), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7)]⟩,
  ⟨(671/30), [(⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨1, by decide⟩,1), (⟨10, by decide⟩,8), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨12, by decide⟩,10), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨13, by decide⟩,11), (⟨14, by decide⟩,12), (⟨15, by decide⟩,13), (⟨20, by decide⟩,18), (⟨7, by decide⟩,6), (⟨16, by decide⟩,14), (⟨19, by decide⟩,17), (⟨17, by decide⟩,15), (⟨18, by decide⟩,16), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7)]⟩,
  ⟨(673/30), [(⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨10, by decide⟩,8), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨12, by decide⟩,10), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨13, by decide⟩,11), (⟨14, by decide⟩,12), (⟨15, by decide⟩,13), (⟨20, by decide⟩,18), (⟨7, by decide⟩,6), (⟨16, by decide⟩,14), (⟨19, by decide⟩,17), (⟨17, by decide⟩,15), (⟨18, by decide⟩,16), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7)]⟩,
  ⟨(449/20), [(⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨10, by decide⟩,8), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨12, by decide⟩,10), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨13, by decide⟩,11), (⟨14, by decide⟩,12), (⟨15, by decide⟩,13), (⟨20, by decide⟩,18), (⟨16, by decide⟩,14), (⟨7, by decide⟩,6), (⟨19, by decide⟩,17), (⟨17, by decide⟩,15), (⟨18, by decide⟩,16), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7)]⟩,
  ⟨(45/2), [(⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨10, by decide⟩,8), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨12, by decide⟩,10), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨13, by decide⟩,11), (⟨14, by decide⟩,12), (⟨15, by decide⟩,13), (⟨20, by decide⟩,18), (⟨16, by decide⟩,14), (⟨19, by decide⟩,17), (⟨7, by decide⟩,6), (⟨17, by decide⟩,15), (⟨18, by decide⟩,16), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7)]⟩,
  ⟨(1581/70), [(⟨9, by decide⟩,7), (⟨4, by decide⟩,3), (⟨10, by decide⟩,8), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨12, by decide⟩,10), (⟨6, by decide⟩,5), (⟨13, by decide⟩,11), (⟨2, by decide⟩,2), (⟨14, by decide⟩,12), (⟨20, by decide⟩,18), (⟨15, by decide⟩,13), (⟨19, by decide⟩,17), (⟨16, by decide⟩,14), (⟨18, by decide⟩,16), (⟨17, by decide⟩,15), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7)]⟩
]
private theorem ramseyCells21Part62_checked :
    ramseyCellCheck 33 (3/10) (45/7) (1581/70) (⟨0, by decide⟩ : Fin 21) (2889/130)
      ramseyCells21Part62 = true := by decide +kernel

private def ramseyCells21Part63 : List (RamseyCell 21) := [
  ⟨(227/10), [(⟨9, by decide⟩,7), (⟨4, by decide⟩,3), (⟨10, by decide⟩,8), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨14, by decide⟩,12), (⟨20, by decide⟩,18), (⟨15, by decide⟩,13), (⟨19, by decide⟩,17), (⟨16, by decide⟩,14), (⟨18, by decide⟩,16), (⟨17, by decide⟩,15), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7)]⟩,
  ⟨(341/15), [(⟨9, by decide⟩,7), (⟨4, by decide⟩,3), (⟨10, by decide⟩,8), (⟨1, by decide⟩,1), (⟨11, by decide⟩,9), (⟨5, by decide⟩,4), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨6, by decide⟩,5), (⟨14, by decide⟩,12), (⟨2, by decide⟩,2), (⟨20, by decide⟩,18), (⟨15, by decide⟩,13), (⟨19, by decide⟩,17), (⟨16, by decide⟩,14), (⟨18, by decide⟩,16), (⟨17, by decide⟩,15), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7)]⟩,
  ⟨(114/5), [(⟨9, by decide⟩,7), (⟨4, by decide⟩,3), (⟨10, by decide⟩,8), (⟨1, by decide⟩,1), (⟨11, by decide⟩,9), (⟨5, by decide⟩,4), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨6, by decide⟩,5), (⟨14, by decide⟩,12), (⟨20, by decide⟩,18), (⟨2, by decide⟩,2), (⟨15, by decide⟩,13), (⟨19, by decide⟩,17), (⟨16, by decide⟩,14), (⟨18, by decide⟩,16), (⟨17, by decide⟩,15), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7)]⟩,
  ⟨(3879/170), [(⟨9, by decide⟩,7), (⟨4, by decide⟩,3), (⟨10, by decide⟩,8), (⟨11, by decide⟩,9), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨6, by decide⟩,5), (⟨20, by decide⟩,18), (⟨14, by decide⟩,12), (⟨2, by decide⟩,2), (⟨19, by decide⟩,17), (⟨15, by decide⟩,13), (⟨18, by decide⟩,16), (⟨16, by decide⟩,14), (⟨17, by decide⟩,15), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7)]⟩,
  ⟨(2967/130), [(⟨9, by decide⟩,7), (⟨4, by decide⟩,3), (⟨10, by decide⟩,8), (⟨11, by decide⟩,9), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨6, by decide⟩,5), (⟨20, by decide⟩,18), (⟨14, by decide⟩,12), (⟨19, by decide⟩,17), (⟨2, by decide⟩,2), (⟨15, by decide⟩,13), (⟨18, by decide⟩,16), (⟨16, by decide⟩,14), (⟨17, by decide⟩,15), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7)]⟩,
  ⟨(1599/70), [(⟨9, by decide⟩,7), (⟨4, by decide⟩,3), (⟨10, by decide⟩,8), (⟨11, by decide⟩,9), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨6, by decide⟩,5), (⟨20, by decide⟩,18), (⟨14, by decide⟩,12), (⟨19, by decide⟩,17), (⟨15, by decide⟩,13), (⟨2, by decide⟩,2), (⟨18, by decide⟩,16), (⟨16, by decide⟩,14), (⟨17, by decide⟩,15), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7)]⟩,
  ⟨(183/8), [(⟨9, by decide⟩,7), (⟨4, by decide⟩,3), (⟨10, by decide⟩,8), (⟨11, by decide⟩,9), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨20, by decide⟩,18), (⟨6, by decide⟩,5), (⟨14, by decide⟩,12), (⟨19, by decide⟩,17), (⟨15, by decide⟩,13), (⟨2, by decide⟩,2), (⟨18, by decide⟩,16), (⟨16, by decide⟩,14), (⟨17, by decide⟩,15), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7)]⟩,
  ⟨(801/35), [(⟨9, by decide⟩,7), (⟨4, by decide⟩,3), (⟨10, by decide⟩,8), (⟨11, by decide⟩,9), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨20, by decide⟩,18), (⟨14, by decide⟩,12), (⟨6, by decide⟩,5), (⟨19, by decide⟩,17), (⟨15, by decide⟩,13), (⟨18, by decide⟩,16), (⟨2, by decide⟩,2), (⟨16, by decide⟩,14), (⟨17, by decide⟩,15), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7)]⟩,
  ⟨(229/10), [(⟨9, by decide⟩,7), (⟨4, by decide⟩,3), (⟨10, by decide⟩,8), (⟨11, by decide⟩,9), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨20, by decide⟩,18), (⟨14, by decide⟩,12), (⟨6, by decide⟩,5), (⟨19, by decide⟩,17), (⟨15, by decide⟩,13), (⟨18, by decide⟩,16), (⟨16, by decide⟩,14), (⟨2, by decide⟩,2), (⟨17, by decide⟩,15), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7)]⟩,
  ⟨(459/20), [(⟨9, by decide⟩,7), (⟨4, by decide⟩,3), (⟨10, by decide⟩,8), (⟨11, by decide⟩,9), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨20, by decide⟩,18), (⟨14, by decide⟩,12), (⟨6, by decide⟩,5), (⟨19, by decide⟩,17), (⟨15, by decide⟩,13), (⟨18, by decide⟩,16), (⟨16, by decide⟩,14), (⟨17, by decide⟩,15), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7)]⟩
]
private theorem ramseyCells21Part63_checked :
    ramseyCellCheck 33 (3/10) (45/7) (459/20) (⟨0, by decide⟩ : Fin 21) (1581/70)
      ramseyCells21Part63 = true := by decide +kernel

private def ramseyCells21Part64 : List (RamseyCell 21) := [
  ⟨(597/26), [(⟨9, by decide⟩,7), (⟨4, by decide⟩,3), (⟨10, by decide⟩,8), (⟨11, by decide⟩,9), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨20, by decide⟩,18), (⟨14, by decide⟩,12), (⟨6, by decide⟩,5), (⟨19, by decide⟩,17), (⟨15, by decide⟩,13), (⟨18, by decide⟩,16), (⟨16, by decide⟩,14), (⟨17, by decide⟩,15), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7)]⟩,
  ⟨(689/30), [(⟨9, by decide⟩,7), (⟨4, by decide⟩,3), (⟨10, by decide⟩,8), (⟨11, by decide⟩,9), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨20, by decide⟩,18), (⟨14, by decide⟩,12), (⟨19, by decide⟩,17), (⟨6, by decide⟩,5), (⟨15, by decide⟩,13), (⟨18, by decide⟩,16), (⟨16, by decide⟩,14), (⟨17, by decide⟩,15), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7)]⟩,
  ⟨(691/30), [(⟨4, by decide⟩,3), (⟨10, by decide⟩,8), (⟨11, by decide⟩,9), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨20, by decide⟩,18), (⟨14, by decide⟩,12), (⟨19, by decide⟩,17), (⟨6, by decide⟩,5), (⟨15, by decide⟩,13), (⟨18, by decide⟩,16), (⟨16, by decide⟩,14), (⟨17, by decide⟩,15), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7), (⟨9, by decide⟩,8)]⟩,
  ⟨(461/20), [(⟨4, by decide⟩,3), (⟨10, by decide⟩,8), (⟨11, by decide⟩,9), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨20, by decide⟩,18), (⟨14, by decide⟩,12), (⟨19, by decide⟩,17), (⟨15, by decide⟩,13), (⟨6, by decide⟩,5), (⟨18, by decide⟩,16), (⟨16, by decide⟩,14), (⟨17, by decide⟩,15), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7), (⟨9, by decide⟩,8)]⟩,
  ⟨(231/10), [(⟨4, by decide⟩,3), (⟨10, by decide⟩,8), (⟨11, by decide⟩,9), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨20, by decide⟩,18), (⟨14, by decide⟩,12), (⟨19, by decide⟩,17), (⟨15, by decide⟩,13), (⟨18, by decide⟩,16), (⟨6, by decide⟩,5), (⟨16, by decide⟩,14), (⟨17, by decide⟩,15), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7), (⟨9, by decide⟩,8)]⟩,
  ⟨(1623/70), [(⟨4, by decide⟩,3), (⟨10, by decide⟩,8), (⟨11, by decide⟩,9), (⟨5, by decide⟩,4), (⟨12, by decide⟩,10), (⟨1, by decide⟩,1), (⟨20, by decide⟩,18), (⟨13, by decide⟩,11), (⟨19, by decide⟩,17), (⟨14, by decide⟩,12), (⟨18, by decide⟩,16), (⟨15, by decide⟩,13), (⟨17, by decide⟩,15), (⟨16, by decide⟩,14), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8)]⟩,
  ⟨(4413/190), [(⟨4, by decide⟩,3), (⟨10, by decide⟩,8), (⟨11, by decide⟩,9), (⟨12, by decide⟩,10), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨20, by decide⟩,18), (⟨13, by decide⟩,11), (⟨19, by decide⟩,17), (⟨14, by decide⟩,12), (⟨18, by decide⟩,16), (⟨15, by decide⟩,13), (⟨17, by decide⟩,15), (⟨16, by decide⟩,14), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8)]⟩,
  ⟨(233/10), [(⟨4, by decide⟩,3), (⟨10, by decide⟩,8), (⟨11, by decide⟩,9), (⟨12, by decide⟩,10), (⟨5, by decide⟩,4), (⟨20, by decide⟩,18), (⟨1, by decide⟩,1), (⟨13, by decide⟩,11), (⟨19, by decide⟩,17), (⟨14, by decide⟩,12), (⟨18, by decide⟩,16), (⟨15, by decide⟩,13), (⟨17, by decide⟩,15), (⟨16, by decide⟩,14), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8)]⟩,
  ⟨(70/3), [(⟨10, by decide⟩,8), (⟨4, by decide⟩,3), (⟨11, by decide⟩,9), (⟨12, by decide⟩,10), (⟨20, by decide⟩,18), (⟨5, by decide⟩,4), (⟨13, by decide⟩,11), (⟨1, by decide⟩,1), (⟨19, by decide⟩,17), (⟨14, by decide⟩,12), (⟨18, by decide⟩,16), (⟨15, by decide⟩,13), (⟨17, by decide⟩,15), (⟨16, by decide⟩,14), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8)]⟩,
  ⟨(117/5), [(⟨10, by decide⟩,8), (⟨4, by decide⟩,3), (⟨11, by decide⟩,9), (⟨12, by decide⟩,10), (⟨20, by decide⟩,18), (⟨5, by decide⟩,4), (⟨13, by decide⟩,11), (⟨19, by decide⟩,17), (⟨1, by decide⟩,1), (⟨14, by decide⟩,12), (⟨18, by decide⟩,16), (⟨15, by decide⟩,13), (⟨17, by decide⟩,15), (⟨16, by decide⟩,14), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8)]⟩
]
private theorem ramseyCells21Part64_checked :
    ramseyCellCheck 33 (3/10) (45/7) (117/5) (⟨0, by decide⟩ : Fin 21) (459/20)
      ramseyCells21Part64 = true := by decide +kernel

private def ramseyCells21Part65 : List (RamseyCell 21) := [
  ⟨(3981/170), [(⟨4, by decide⟩,3), (⟨11, by decide⟩,9), (⟨20, by decide⟩,18), (⟨12, by decide⟩,10), (⟨5, by decide⟩,4), (⟨19, by decide⟩,17), (⟨13, by decide⟩,11), (⟨1, by decide⟩,1), (⟨18, by decide⟩,16), (⟨14, by decide⟩,12), (⟨17, by decide⟩,15), (⟨15, by decide⟩,13), (⟨16, by decide⟩,14), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8), (⟨10, by decide⟩,9)]⟩,
  ⟨(609/26), [(⟨4, by decide⟩,3), (⟨11, by decide⟩,9), (⟨20, by decide⟩,18), (⟨12, by decide⟩,10), (⟨5, by decide⟩,4), (⟨19, by decide⟩,17), (⟨13, by decide⟩,11), (⟨18, by decide⟩,16), (⟨1, by decide⟩,1), (⟨14, by decide⟩,12), (⟨17, by decide⟩,15), (⟨15, by decide⟩,13), (⟨16, by decide⟩,14), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8), (⟨10, by decide⟩,9)]⟩,
  ⟨(1641/70), [(⟨4, by decide⟩,3), (⟨11, by decide⟩,9), (⟨20, by decide⟩,18), (⟨12, by decide⟩,10), (⟨5, by decide⟩,4), (⟨19, by decide⟩,17), (⟨13, by decide⟩,11), (⟨18, by decide⟩,16), (⟨14, by decide⟩,12), (⟨1, by decide⟩,1), (⟨17, by decide⟩,15), (⟨15, by decide⟩,13), (⟨16, by decide⟩,14), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8), (⟨10, by decide⟩,9)]⟩,
  ⟨(939/40), [(⟨4, by decide⟩,3), (⟨11, by decide⟩,9), (⟨20, by decide⟩,18), (⟨12, by decide⟩,10), (⟨19, by decide⟩,17), (⟨5, by decide⟩,4), (⟨13, by decide⟩,11), (⟨18, by decide⟩,16), (⟨14, by decide⟩,12), (⟨1, by decide⟩,1), (⟨17, by decide⟩,15), (⟨15, by decide⟩,13), (⟨16, by decide⟩,14), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8), (⟨10, by decide⟩,9)]⟩,
  ⟨(822/35), [(⟨4, by decide⟩,3), (⟨11, by decide⟩,9), (⟨20, by decide⟩,18), (⟨12, by decide⟩,10), (⟨19, by decide⟩,17), (⟨13, by decide⟩,11), (⟨5, by decide⟩,4), (⟨18, by decide⟩,16), (⟨14, by decide⟩,12), (⟨17, by decide⟩,15), (⟨1, by decide⟩,1), (⟨15, by decide⟩,13), (⟨16, by decide⟩,14), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8), (⟨10, by decide⟩,9)]⟩,
  ⟨(47/2), [(⟨4, by decide⟩,3), (⟨11, by decide⟩,9), (⟨20, by decide⟩,18), (⟨12, by decide⟩,10), (⟨19, by decide⟩,17), (⟨13, by decide⟩,11), (⟨5, by decide⟩,4), (⟨18, by decide⟩,16), (⟨14, by decide⟩,12), (⟨17, by decide⟩,15), (⟨15, by decide⟩,13), (⟨1, by decide⟩,1), (⟨16, by decide⟩,14), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8), (⟨10, by decide⟩,9)]⟩,
  ⟨(471/20), [(⟨4, by decide⟩,3), (⟨11, by decide⟩,9), (⟨20, by decide⟩,18), (⟨12, by decide⟩,10), (⟨19, by decide⟩,17), (⟨13, by decide⟩,11), (⟨5, by decide⟩,4), (⟨18, by decide⟩,16), (⟨14, by decide⟩,12), (⟨17, by decide⟩,15), (⟨15, by decide⟩,13), (⟨16, by decide⟩,14), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8), (⟨10, by decide⟩,9)]⟩,
  ⟨(3063/130), [(⟨11, by decide⟩,9), (⟨20, by decide⟩,18), (⟨12, by decide⟩,10), (⟨19, by decide⟩,17), (⟨13, by decide⟩,11), (⟨5, by decide⟩,4), (⟨18, by decide⟩,16), (⟨14, by decide⟩,12), (⟨17, by decide⟩,15), (⟨15, by decide⟩,13), (⟨16, by decide⟩,14), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8), (⟨10, by decide⟩,9), (⟨4, by decide⟩,4)]⟩,
  ⟨(709/30), [(⟨11, by decide⟩,9), (⟨20, by decide⟩,18), (⟨12, by decide⟩,10), (⟨19, by decide⟩,17), (⟨13, by decide⟩,11), (⟨18, by decide⟩,16), (⟨5, by decide⟩,4), (⟨14, by decide⟩,12), (⟨17, by decide⟩,15), (⟨15, by decide⟩,13), (⟨16, by decide⟩,14), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8), (⟨10, by decide⟩,9), (⟨4, by decide⟩,4)]⟩,
  ⟨(473/20), [(⟨11, by decide⟩,9), (⟨20, by decide⟩,18), (⟨12, by decide⟩,10), (⟨19, by decide⟩,17), (⟨13, by decide⟩,11), (⟨18, by decide⟩,16), (⟨14, by decide⟩,12), (⟨5, by decide⟩,4), (⟨17, by decide⟩,15), (⟨15, by decide⟩,13), (⟨16, by decide⟩,14), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8), (⟨10, by decide⟩,9), (⟨4, by decide⟩,4)]⟩
]
private theorem ramseyCells21Part65_checked :
    ramseyCellCheck 33 (3/10) (45/7) (473/20) (⟨0, by decide⟩ : Fin 21) (117/5)
      ramseyCells21Part65 = true := by decide +kernel

private def ramseyCells21Part66 : List (RamseyCell 21) := [
  ⟨(237/10), [(⟨11, by decide⟩,9), (⟨20, by decide⟩,18), (⟨12, by decide⟩,10), (⟨19, by decide⟩,17), (⟨13, by decide⟩,11), (⟨18, by decide⟩,16), (⟨14, by decide⟩,12), (⟨17, by decide⟩,15), (⟨5, by decide⟩,4), (⟨15, by decide⟩,13), (⟨16, by decide⟩,14), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8), (⟨10, by decide⟩,9), (⟨4, by decide⟩,4)]⟩,
  ⟨(1899/80), [(⟨19, by decide⟩,17), (⟨12, by decide⟩,10), (⟨18, by decide⟩,16), (⟨13, by decide⟩,11), (⟨17, by decide⟩,15), (⟨14, by decide⟩,12), (⟨16, by decide⟩,14), (⟨15, by decide⟩,13), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8), (⟨10, by decide⟩,9), (⟨4, by decide⟩,4), (⟨20, by decide⟩,19), (⟨11, by decide⟩,10)]⟩,
  ⟨(333/14), [(⟨19, by decide⟩,17), (⟨12, by decide⟩,10), (⟨18, by decide⟩,16), (⟨13, by decide⟩,11), (⟨17, by decide⟩,15), (⟨14, by decide⟩,12), (⟨16, by decide⟩,14), (⟨15, by decide⟩,13), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8), (⟨10, by decide⟩,9), (⟨20, by decide⟩,19), (⟨4, by decide⟩,4), (⟨11, by decide⟩,10)]⟩,
  ⟨(4527/190), [(⟨19, by decide⟩,17), (⟨12, by decide⟩,10), (⟨18, by decide⟩,16), (⟨13, by decide⟩,11), (⟨17, by decide⟩,15), (⟨14, by decide⟩,12), (⟨16, by decide⟩,14), (⟨15, by decide⟩,13), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8), (⟨10, by decide⟩,9), (⟨20, by decide⟩,19), (⟨11, by decide⟩,10), (⟨4, by decide⟩,4)]⟩,
  ⟨(239/10), [(⟨12, by decide⟩,10), (⟨18, by decide⟩,16), (⟨13, by decide⟩,11), (⟨17, by decide⟩,15), (⟨14, by decide⟩,12), (⟨16, by decide⟩,14), (⟨15, by decide⟩,13), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8), (⟨10, by decide⟩,9), (⟨20, by decide⟩,19), (⟨11, by decide⟩,10), (⟨4, by decide⟩,4), (⟨19, by decide⟩,18)]⟩,
  ⟨(359/15), [(⟨18, by decide⟩,16), (⟨13, by decide⟩,11), (⟨17, by decide⟩,15), (⟨14, by decide⟩,12), (⟨16, by decide⟩,14), (⟨15, by decide⟩,13), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨9, by decide⟩,8), (⟨3, by decide⟩,3), (⟨10, by decide⟩,9), (⟨20, by decide⟩,19), (⟨11, by decide⟩,10), (⟨19, by decide⟩,18), (⟨4, by decide⟩,4), (⟨12, by decide⟩,11)]⟩,
  ⟨24, [(⟨13, by decide⟩,11), (⟨17, by decide⟩,15), (⟨14, by decide⟩,12), (⟨16, by decide⟩,14), (⟨15, by decide⟩,13), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨9, by decide⟩,8), (⟨3, by decide⟩,3), (⟨10, by decide⟩,9), (⟨20, by decide⟩,19), (⟨11, by decide⟩,10), (⟨19, by decide⟩,18), (⟨4, by decide⟩,4), (⟨12, by decide⟩,11), (⟨18, by decide⟩,17)]⟩,
  ⟨(4083/170), [(⟨17, by decide⟩,15), (⟨13, by decide⟩,11), (⟨16, by decide⟩,14), (⟨14, by decide⟩,12), (⟨15, by decide⟩,13), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨9, by decide⟩,8), (⟨3, by decide⟩,3), (⟨20, by decide⟩,19), (⟨10, by decide⟩,9), (⟨19, by decide⟩,18), (⟨11, by decide⟩,10), (⟨4, by decide⟩,4), (⟨18, by decide⟩,17), (⟨12, by decide⟩,11)]⟩,
  ⟨(3123/130), [(⟨13, by decide⟩,11), (⟨16, by decide⟩,14), (⟨14, by decide⟩,12), (⟨15, by decide⟩,13), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨9, by decide⟩,8), (⟨3, by decide⟩,3), (⟨20, by decide⟩,19), (⟨10, by decide⟩,9), (⟨19, by decide⟩,18), (⟨11, by decide⟩,10), (⟨4, by decide⟩,4), (⟨18, by decide⟩,17), (⟨12, by decide⟩,11), (⟨17, by decide⟩,16)]⟩,
  ⟨(1683/70), [(⟨16, by decide⟩,14), (⟨14, by decide⟩,12), (⟨15, by decide⟩,13), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨9, by decide⟩,8), (⟨3, by decide⟩,3), (⟨20, by decide⟩,19), (⟨10, by decide⟩,9), (⟨19, by decide⟩,18), (⟨11, by decide⟩,10), (⟨4, by decide⟩,4), (⟨18, by decide⟩,17), (⟨12, by decide⟩,11), (⟨17, by decide⟩,16), (⟨13, by decide⟩,12)]⟩
]
private theorem ramseyCells21Part66_checked :
    ramseyCellCheck 33 (3/10) (45/7) (1683/70) (⟨0, by decide⟩ : Fin 21) (473/20)
      ramseyCells21Part66 = true := by decide +kernel

private def ramseyCells21Part67 : List (RamseyCell 21) := [
  ⟨(963/40), [(⟨16, by decide⟩,14), (⟨14, by decide⟩,12), (⟨15, by decide⟩,13), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨9, by decide⟩,8), (⟨3, by decide⟩,3), (⟨20, by decide⟩,19), (⟨10, by decide⟩,9), (⟨19, by decide⟩,18), (⟨11, by decide⟩,10), (⟨18, by decide⟩,17), (⟨4, by decide⟩,4), (⟨12, by decide⟩,11), (⟨17, by decide⟩,16), (⟨13, by decide⟩,12)]⟩,
  ⟨(843/35), [(⟨14, by decide⟩,12), (⟨15, by decide⟩,13), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨9, by decide⟩,8), (⟨3, by decide⟩,3), (⟨20, by decide⟩,19), (⟨10, by decide⟩,9), (⟨19, by decide⟩,18), (⟨11, by decide⟩,10), (⟨18, by decide⟩,17), (⟨12, by decide⟩,11), (⟨4, by decide⟩,4), (⟨17, by decide⟩,16), (⟨13, by decide⟩,12), (⟨16, by decide⟩,15)]⟩,
  ⟨(241/10), [(⟨15, by decide⟩,13), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨9, by decide⟩,8), (⟨3, by decide⟩,3), (⟨20, by decide⟩,19), (⟨10, by decide⟩,9), (⟨19, by decide⟩,18), (⟨11, by decide⟩,10), (⟨18, by decide⟩,17), (⟨12, by decide⟩,11), (⟨4, by decide⟩,4), (⟨17, by decide⟩,16), (⟨13, by decide⟩,12), (⟨16, by decide⟩,15), (⟨14, by decide⟩,13)]⟩,
  ⟨(4107/170), [(⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨9, by decide⟩,8), (⟨3, by decide⟩,3), (⟨20, by decide⟩,19), (⟨10, by decide⟩,9), (⟨19, by decide⟩,18), (⟨11, by decide⟩,10), (⟨18, by decide⟩,17), (⟨12, by decide⟩,11), (⟨4, by decide⟩,4), (⟨17, by decide⟩,16), (⟨13, by decide⟩,12), (⟨16, by decide⟩,15), (⟨14, by decide⟩,13), (⟨15, by decide⟩,14)]⟩,
  ⟨(3141/130), [(⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨9, by decide⟩,8), (⟨20, by decide⟩,19), (⟨3, by decide⟩,3), (⟨10, by decide⟩,9), (⟨19, by decide⟩,18), (⟨11, by decide⟩,10), (⟨18, by decide⟩,17), (⟨12, by decide⟩,11), (⟨4, by decide⟩,4), (⟨17, by decide⟩,16), (⟨13, by decide⟩,12), (⟨16, by decide⟩,15), (⟨14, by decide⟩,13), (⟨15, by decide⟩,14)]⟩,
  ⟨(727/30), [(⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨9, by decide⟩,8), (⟨20, by decide⟩,19), (⟨3, by decide⟩,3), (⟨10, by decide⟩,9), (⟨19, by decide⟩,18), (⟨11, by decide⟩,10), (⟨18, by decide⟩,17), (⟨12, by decide⟩,11), (⟨17, by decide⟩,16), (⟨4, by decide⟩,4), (⟨13, by decide⟩,12), (⟨16, by decide⟩,15), (⟨14, by decide⟩,13), (⟨15, by decide⟩,14)]⟩,
  ⟨(97/4), [(⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨9, by decide⟩,8), (⟨20, by decide⟩,19), (⟨3, by decide⟩,3), (⟨10, by decide⟩,9), (⟨19, by decide⟩,18), (⟨11, by decide⟩,10), (⟨18, by decide⟩,17), (⟨12, by decide⟩,11), (⟨17, by decide⟩,16), (⟨13, by decide⟩,12), (⟨4, by decide⟩,4), (⟨16, by decide⟩,15), (⟨14, by decide⟩,13), (⟨15, by decide⟩,14)]⟩,
  ⟨(243/10), [(⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨9, by decide⟩,8), (⟨20, by decide⟩,19), (⟨3, by decide⟩,3), (⟨10, by decide⟩,9), (⟨19, by decide⟩,18), (⟨11, by decide⟩,10), (⟨18, by decide⟩,17), (⟨12, by decide⟩,11), (⟨17, by decide⟩,16), (⟨13, by decide⟩,12), (⟨16, by decide⟩,15), (⟨4, by decide⟩,4), (⟨14, by decide⟩,13), (⟨15, by decide⟩,14)]⟩,
  ⟨(1947/80), [(⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨1, by decide⟩,1), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨20, by decide⟩,19), (⟨9, by decide⟩,8), (⟨3, by decide⟩,3), (⟨19, by decide⟩,18), (⟨10, by decide⟩,9), (⟨18, by decide⟩,17), (⟨11, by decide⟩,10), (⟨17, by decide⟩,16), (⟨12, by decide⟩,11), (⟨16, by decide⟩,15), (⟨13, by decide⟩,12), (⟨15, by decide⟩,14), (⟨14, by decide⟩,13), (⟨4, by decide⟩,4)]⟩,
  ⟨(1707/70), [(⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨1, by decide⟩,1), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨20, by decide⟩,19), (⟨9, by decide⟩,8), (⟨19, by decide⟩,18), (⟨3, by decide⟩,3), (⟨10, by decide⟩,9), (⟨18, by decide⟩,17), (⟨11, by decide⟩,10), (⟨17, by decide⟩,16), (⟨12, by decide⟩,11), (⟨16, by decide⟩,15), (⟨13, by decide⟩,12), (⟨15, by decide⟩,14), (⟨14, by decide⟩,13), (⟨4, by decide⟩,4)]⟩
]
private theorem ramseyCells21Part67_checked :
    ramseyCellCheck 33 (3/10) (45/7) (1707/70) (⟨0, by decide⟩ : Fin 21) (1683/70)
      ramseyCells21Part67 = true := by decide +kernel

private def ramseyCells21Part68 : List (RamseyCell 21) := [
  ⟨(49/2), [(⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨1, by decide⟩,1), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨20, by decide⟩,19), (⟨9, by decide⟩,8), (⟨19, by decide⟩,18), (⟨10, by decide⟩,9), (⟨3, by decide⟩,3), (⟨18, by decide⟩,17), (⟨11, by decide⟩,10), (⟨17, by decide⟩,16), (⟨12, by decide⟩,11), (⟨16, by decide⟩,15), (⟨13, by decide⟩,12), (⟨15, by decide⟩,14), (⟨14, by decide⟩,13), (⟨4, by decide⟩,4)]⟩,
  ⟨(737/30), [(⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨1, by decide⟩,1), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨2, by decide⟩,2), (⟨20, by decide⟩,19), (⟨9, by decide⟩,8), (⟨19, by decide⟩,18), (⟨10, by decide⟩,9), (⟨18, by decide⟩,17), (⟨3, by decide⟩,3), (⟨11, by decide⟩,10), (⟨17, by decide⟩,16), (⟨12, by decide⟩,11), (⟨16, by decide⟩,15), (⟨13, by decide⟩,12), (⟨15, by decide⟩,14), (⟨14, by decide⟩,13), (⟨4, by decide⟩,4)]⟩,
  ⟨(123/5), [(⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨1, by decide⟩,1), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨20, by decide⟩,19), (⟨2, by decide⟩,2), (⟨9, by decide⟩,8), (⟨19, by decide⟩,18), (⟨10, by decide⟩,9), (⟨18, by decide⟩,17), (⟨3, by decide⟩,3), (⟨11, by decide⟩,10), (⟨17, by decide⟩,16), (⟨12, by decide⟩,11), (⟨16, by decide⟩,15), (⟨13, by decide⟩,12), (⟨15, by decide⟩,14), (⟨14, by decide⟩,13), (⟨4, by decide⟩,4)]⟩,
  ⟨(345/14), [(⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨1, by decide⟩,1), (⟨7, by decide⟩,6), (⟨20, by decide⟩,19), (⟨8, by decide⟩,7), (⟨2, by decide⟩,2), (⟨19, by decide⟩,18), (⟨9, by decide⟩,8), (⟨18, by decide⟩,17), (⟨10, by decide⟩,9), (⟨3, by decide⟩,3), (⟨17, by decide⟩,16), (⟨11, by decide⟩,10), (⟨16, by decide⟩,15), (⟨12, by decide⟩,11), (⟨15, by decide⟩,14), (⟨13, by decide⟩,12), (⟨14, by decide⟩,13), (⟨4, by decide⟩,4)]⟩,
  ⟨(987/40), [(⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨1, by decide⟩,1), (⟨7, by decide⟩,6), (⟨20, by decide⟩,19), (⟨8, by decide⟩,7), (⟨2, by decide⟩,2), (⟨19, by decide⟩,18), (⟨9, by decide⟩,8), (⟨18, by decide⟩,17), (⟨10, by decide⟩,9), (⟨17, by decide⟩,16), (⟨3, by decide⟩,3), (⟨11, by decide⟩,10), (⟨16, by decide⟩,15), (⟨12, by decide⟩,11), (⟨15, by decide⟩,14), (⟨13, by decide⟩,12), (⟨14, by decide⟩,13), (⟨4, by decide⟩,4)]⟩,
  ⟨(4209/170), [(⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨1, by decide⟩,1), (⟨7, by decide⟩,6), (⟨20, by decide⟩,19), (⟨8, by decide⟩,7), (⟨2, by decide⟩,2), (⟨19, by decide⟩,18), (⟨9, by decide⟩,8), (⟨18, by decide⟩,17), (⟨10, by decide⟩,9), (⟨17, by decide⟩,16), (⟨11, by decide⟩,10), (⟨3, by decide⟩,3), (⟨16, by decide⟩,15), (⟨12, by decide⟩,11), (⟨15, by decide⟩,14), (⟨13, by decide⟩,12), (⟨14, by decide⟩,13), (⟨4, by decide⟩,4)]⟩,
  ⟨(3219/130), [(⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨1, by decide⟩,1), (⟨7, by decide⟩,6), (⟨20, by decide⟩,19), (⟨8, by decide⟩,7), (⟨19, by decide⟩,18), (⟨2, by decide⟩,2), (⟨9, by decide⟩,8), (⟨18, by decide⟩,17), (⟨10, by decide⟩,9), (⟨17, by decide⟩,16), (⟨11, by decide⟩,10), (⟨3, by decide⟩,3), (⟨16, by decide⟩,15), (⟨12, by decide⟩,11), (⟨15, by decide⟩,14), (⟨13, by decide⟩,12), (⟨14, by decide⟩,13), (⟨4, by decide⟩,4)]⟩,
  ⟨(149/6), [(⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨1, by decide⟩,1), (⟨7, by decide⟩,6), (⟨20, by decide⟩,19), (⟨8, by decide⟩,7), (⟨19, by decide⟩,18), (⟨2, by decide⟩,2), (⟨9, by decide⟩,8), (⟨18, by decide⟩,17), (⟨10, by decide⟩,9), (⟨17, by decide⟩,16), (⟨11, by decide⟩,10), (⟨16, by decide⟩,15), (⟨3, by decide⟩,3), (⟨12, by decide⟩,11), (⟨15, by decide⟩,14), (⟨13, by decide⟩,12), (⟨14, by decide⟩,13), (⟨4, by decide⟩,4)]⟩,
  ⟨(497/20), [(⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨1, by decide⟩,1), (⟨7, by decide⟩,6), (⟨20, by decide⟩,19), (⟨8, by decide⟩,7), (⟨19, by decide⟩,18), (⟨2, by decide⟩,2), (⟨9, by decide⟩,8), (⟨18, by decide⟩,17), (⟨10, by decide⟩,9), (⟨17, by decide⟩,16), (⟨11, by decide⟩,10), (⟨16, by decide⟩,15), (⟨12, by decide⟩,11), (⟨3, by decide⟩,3), (⟨15, by decide⟩,14), (⟨13, by decide⟩,12), (⟨14, by decide⟩,13), (⟨4, by decide⟩,4)]⟩,
  ⟨(249/10), [(⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨1, by decide⟩,1), (⟨7, by decide⟩,6), (⟨20, by decide⟩,19), (⟨8, by decide⟩,7), (⟨19, by decide⟩,18), (⟨2, by decide⟩,2), (⟨9, by decide⟩,8), (⟨18, by decide⟩,17), (⟨10, by decide⟩,9), (⟨17, by decide⟩,16), (⟨11, by decide⟩,10), (⟨16, by decide⟩,15), (⟨12, by decide⟩,11), (⟨15, by decide⟩,14), (⟨3, by decide⟩,3), (⟨13, by decide⟩,12), (⟨14, by decide⟩,13), (⟨4, by decide⟩,4)]⟩
]
private theorem ramseyCells21Part68_checked :
    ramseyCellCheck 33 (3/10) (45/7) (249/10) (⟨0, by decide⟩ : Fin 21) (1707/70)
      ramseyCells21Part68 = true := by decide +kernel

private def ramseyCells21Part69 : List (RamseyCell 21) := [
  ⟨(399/16), [(⟨6, by decide⟩,5), (⟨1, by decide⟩,1), (⟨20, by decide⟩,19), (⟨7, by decide⟩,6), (⟨19, by decide⟩,18), (⟨8, by decide⟩,7), (⟨2, by decide⟩,2), (⟨18, by decide⟩,17), (⟨9, by decide⟩,8), (⟨17, by decide⟩,16), (⟨10, by decide⟩,9), (⟨16, by decide⟩,15), (⟨11, by decide⟩,10), (⟨15, by decide⟩,14), (⟨12, by decide⟩,11), (⟨14, by decide⟩,13), (⟨13, by decide⟩,12), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5)]⟩,
  ⟨(4743/190), [(⟨6, by decide⟩,5), (⟨1, by decide⟩,1), (⟨20, by decide⟩,19), (⟨7, by decide⟩,6), (⟨19, by decide⟩,18), (⟨8, by decide⟩,7), (⟨18, by decide⟩,17), (⟨2, by decide⟩,2), (⟨9, by decide⟩,8), (⟨17, by decide⟩,16), (⟨10, by decide⟩,9), (⟨16, by decide⟩,15), (⟨11, by decide⟩,10), (⟨15, by decide⟩,14), (⟨12, by decide⟩,11), (⟨14, by decide⟩,13), (⟨13, by decide⟩,12), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5)]⟩,
  ⟨(1749/70), [(⟨6, by decide⟩,5), (⟨20, by decide⟩,19), (⟨1, by decide⟩,1), (⟨7, by decide⟩,6), (⟨19, by decide⟩,18), (⟨8, by decide⟩,7), (⟨18, by decide⟩,17), (⟨2, by decide⟩,2), (⟨9, by decide⟩,8), (⟨17, by decide⟩,16), (⟨10, by decide⟩,9), (⟨16, by decide⟩,15), (⟨11, by decide⟩,10), (⟨15, by decide⟩,14), (⟨12, by decide⟩,11), (⟨14, by decide⟩,13), (⟨13, by decide⟩,12), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5)]⟩,
  ⟨(251/10), [(⟨6, by decide⟩,5), (⟨20, by decide⟩,19), (⟨1, by decide⟩,1), (⟨7, by decide⟩,6), (⟨19, by decide⟩,18), (⟨8, by decide⟩,7), (⟨18, by decide⟩,17), (⟨9, by decide⟩,8), (⟨2, by decide⟩,2), (⟨17, by decide⟩,16), (⟨10, by decide⟩,9), (⟨16, by decide⟩,15), (⟨11, by decide⟩,10), (⟨15, by decide⟩,14), (⟨12, by decide⟩,11), (⟨14, by decide⟩,13), (⟨13, by decide⟩,12), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5)]⟩,
  ⟨(151/6), [(⟨6, by decide⟩,5), (⟨20, by decide⟩,19), (⟨7, by decide⟩,6), (⟨1, by decide⟩,1), (⟨19, by decide⟩,18), (⟨8, by decide⟩,7), (⟨18, by decide⟩,17), (⟨9, by decide⟩,8), (⟨17, by decide⟩,16), (⟨2, by decide⟩,2), (⟨10, by decide⟩,9), (⟨16, by decide⟩,15), (⟨11, by decide⟩,10), (⟨15, by decide⟩,14), (⟨12, by decide⟩,11), (⟨14, by decide⟩,13), (⟨13, by decide⟩,12), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5)]⟩,
  ⟨(126/5), [(⟨6, by decide⟩,5), (⟨20, by decide⟩,19), (⟨7, by decide⟩,6), (⟨19, by decide⟩,18), (⟨1, by decide⟩,1), (⟨8, by decide⟩,7), (⟨18, by decide⟩,17), (⟨9, by decide⟩,8), (⟨17, by decide⟩,16), (⟨2, by decide⟩,2), (⟨10, by decide⟩,9), (⟨16, by decide⟩,15), (⟨11, by decide⟩,10), (⟨15, by decide⟩,14), (⟨12, by decide⟩,11), (⟨14, by decide⟩,13), (⟨13, by decide⟩,12), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5)]⟩,
  ⟨(1767/70), [(⟨20, by decide⟩,19), (⟨6, by decide⟩,5), (⟨19, by decide⟩,18), (⟨7, by decide⟩,6), (⟨1, by decide⟩,1), (⟨18, by decide⟩,17), (⟨8, by decide⟩,7), (⟨17, by decide⟩,16), (⟨9, by decide⟩,8), (⟨2, by decide⟩,2), (⟨16, by decide⟩,15), (⟨10, by decide⟩,9), (⟨15, by decide⟩,14), (⟨11, by decide⟩,10), (⟨14, by decide⟩,13), (⟨12, by decide⟩,11), (⟨13, by decide⟩,12), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5)]⟩,
  ⟨(1011/40), [(⟨20, by decide⟩,19), (⟨6, by decide⟩,5), (⟨19, by decide⟩,18), (⟨7, by decide⟩,6), (⟨1, by decide⟩,1), (⟨18, by decide⟩,17), (⟨8, by decide⟩,7), (⟨17, by decide⟩,16), (⟨9, by decide⟩,8), (⟨16, by decide⟩,15), (⟨2, by decide⟩,2), (⟨10, by decide⟩,9), (⟨15, by decide⟩,14), (⟨11, by decide⟩,10), (⟨14, by decide⟩,13), (⟨12, by decide⟩,11), (⟨13, by decide⟩,12), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5)]⟩,
  ⟨(507/20), [(⟨20, by decide⟩,19), (⟨6, by decide⟩,5), (⟨19, by decide⟩,18), (⟨7, by decide⟩,6), (⟨1, by decide⟩,1), (⟨18, by decide⟩,17), (⟨8, by decide⟩,7), (⟨17, by decide⟩,16), (⟨9, by decide⟩,8), (⟨16, by decide⟩,15), (⟨10, by decide⟩,9), (⟨2, by decide⟩,2), (⟨15, by decide⟩,14), (⟨11, by decide⟩,10), (⟨14, by decide⟩,13), (⟨12, by decide⟩,11), (⟨13, by decide⟩,12), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5)]⟩,
  ⟨(4311/170), [(⟨6, by decide⟩,5), (⟨19, by decide⟩,18), (⟨7, by decide⟩,6), (⟨1, by decide⟩,1), (⟨18, by decide⟩,17), (⟨8, by decide⟩,7), (⟨17, by decide⟩,16), (⟨9, by decide⟩,8), (⟨16, by decide⟩,15), (⟨10, by decide⟩,9), (⟨2, by decide⟩,2), (⟨15, by decide⟩,14), (⟨11, by decide⟩,10), (⟨14, by decide⟩,13), (⟨12, by decide⟩,11), (⟨13, by decide⟩,12), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5), (⟨20, by decide⟩,20)]⟩
]
private theorem ramseyCells21Part69_checked :
    ramseyCellCheck 33 (3/10) (45/7) (4311/170) (⟨0, by decide⟩ : Fin 21) (249/10)
      ramseyCells21Part69 = true := by decide +kernel

private def ramseyCells21Part70 : List (RamseyCell 21) := [
  ⟨(3297/130), [(⟨6, by decide⟩,5), (⟨19, by decide⟩,18), (⟨7, by decide⟩,6), (⟨18, by decide⟩,17), (⟨1, by decide⟩,1), (⟨8, by decide⟩,7), (⟨17, by decide⟩,16), (⟨9, by decide⟩,8), (⟨16, by decide⟩,15), (⟨10, by decide⟩,9), (⟨2, by decide⟩,2), (⟨15, by decide⟩,14), (⟨11, by decide⟩,10), (⟨14, by decide⟩,13), (⟨12, by decide⟩,11), (⟨13, by decide⟩,12), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5), (⟨20, by decide⟩,20)]⟩,
  ⟨(763/30), [(⟨6, by decide⟩,5), (⟨19, by decide⟩,18), (⟨7, by decide⟩,6), (⟨18, by decide⟩,17), (⟨1, by decide⟩,1), (⟨8, by decide⟩,7), (⟨17, by decide⟩,16), (⟨9, by decide⟩,8), (⟨16, by decide⟩,15), (⟨10, by decide⟩,9), (⟨15, by decide⟩,14), (⟨2, by decide⟩,2), (⟨11, by decide⟩,10), (⟨14, by decide⟩,13), (⟨12, by decide⟩,11), (⟨13, by decide⟩,12), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5), (⟨20, by decide⟩,20)]⟩,
  ⟨(509/20), [(⟨6, by decide⟩,5), (⟨19, by decide⟩,18), (⟨7, by decide⟩,6), (⟨18, by decide⟩,17), (⟨1, by decide⟩,1), (⟨8, by decide⟩,7), (⟨17, by decide⟩,16), (⟨9, by decide⟩,8), (⟨16, by decide⟩,15), (⟨10, by decide⟩,9), (⟨15, by decide⟩,14), (⟨11, by decide⟩,10), (⟨2, by decide⟩,2), (⟨14, by decide⟩,13), (⟨12, by decide⟩,11), (⟨13, by decide⟩,12), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5), (⟨20, by decide⟩,20)]⟩,
  ⟨(51/2), [(⟨6, by decide⟩,5), (⟨19, by decide⟩,18), (⟨7, by decide⟩,6), (⟨18, by decide⟩,17), (⟨1, by decide⟩,1), (⟨8, by decide⟩,7), (⟨17, by decide⟩,16), (⟨9, by decide⟩,8), (⟨16, by decide⟩,15), (⟨10, by decide⟩,9), (⟨15, by decide⟩,14), (⟨11, by decide⟩,10), (⟨14, by decide⟩,13), (⟨2, by decide⟩,2), (⟨12, by decide⟩,11), (⟨13, by decide⟩,12), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5), (⟨20, by decide⟩,20)]⟩,
  ⟨(2043/80), [(⟨19, by decide⟩,18), (⟨6, by decide⟩,5), (⟨18, by decide⟩,17), (⟨7, by decide⟩,6), (⟨1, by decide⟩,1), (⟨17, by decide⟩,16), (⟨8, by decide⟩,7), (⟨16, by decide⟩,15), (⟨9, by decide⟩,8), (⟨15, by decide⟩,14), (⟨10, by decide⟩,9), (⟨14, by decide⟩,13), (⟨11, by decide⟩,10), (⟨13, by decide⟩,12), (⟨12, by decide⟩,11), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨20, by decide⟩,20), (⟨5, by decide⟩,5)]⟩,
  ⟨(4857/190), [(⟨19, by decide⟩,18), (⟨6, by decide⟩,5), (⟨18, by decide⟩,17), (⟨7, by decide⟩,6), (⟨17, by decide⟩,16), (⟨1, by decide⟩,1), (⟨8, by decide⟩,7), (⟨16, by decide⟩,15), (⟨9, by decide⟩,8), (⟨15, by decide⟩,14), (⟨10, by decide⟩,9), (⟨14, by decide⟩,13), (⟨11, by decide⟩,10), (⟨13, by decide⟩,12), (⟨12, by decide⟩,11), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨20, by decide⟩,20), (⟨5, by decide⟩,5)]⟩,
  ⟨(1791/70), [(⟨6, by decide⟩,5), (⟨18, by decide⟩,17), (⟨7, by decide⟩,6), (⟨17, by decide⟩,16), (⟨1, by decide⟩,1), (⟨8, by decide⟩,7), (⟨16, by decide⟩,15), (⟨9, by decide⟩,8), (⟨15, by decide⟩,14), (⟨10, by decide⟩,9), (⟨14, by decide⟩,13), (⟨11, by decide⟩,10), (⟨13, by decide⟩,12), (⟨12, by decide⟩,11), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨20, by decide⟩,20), (⟨5, by decide⟩,5), (⟨19, by decide⟩,19)]⟩,
  ⟨(257/10), [(⟨6, by decide⟩,5), (⟨18, by decide⟩,17), (⟨7, by decide⟩,6), (⟨17, by decide⟩,16), (⟨8, by decide⟩,7), (⟨1, by decide⟩,1), (⟨16, by decide⟩,15), (⟨9, by decide⟩,8), (⟨15, by decide⟩,14), (⟨10, by decide⟩,9), (⟨14, by decide⟩,13), (⟨11, by decide⟩,10), (⟨13, by decide⟩,12), (⟨12, by decide⟩,11), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨20, by decide⟩,20), (⟨5, by decide⟩,5), (⟨19, by decide⟩,19)]⟩,
  ⟨(773/30), [(⟨18, by decide⟩,17), (⟨7, by decide⟩,6), (⟨17, by decide⟩,16), (⟨8, by decide⟩,7), (⟨16, by decide⟩,15), (⟨1, by decide⟩,1), (⟨9, by decide⟩,8), (⟨15, by decide⟩,14), (⟨10, by decide⟩,9), (⟨14, by decide⟩,13), (⟨11, by decide⟩,10), (⟨13, by decide⟩,12), (⟨12, by decide⟩,11), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨20, by decide⟩,20), (⟨5, by decide⟩,5), (⟨19, by decide⟩,19), (⟨6, by decide⟩,6)]⟩,
  ⟨(129/5), [(⟨7, by decide⟩,6), (⟨17, by decide⟩,16), (⟨8, by decide⟩,7), (⟨16, by decide⟩,15), (⟨1, by decide⟩,1), (⟨9, by decide⟩,8), (⟨15, by decide⟩,14), (⟨10, by decide⟩,9), (⟨14, by decide⟩,13), (⟨11, by decide⟩,10), (⟨13, by decide⟩,12), (⟨12, by decide⟩,11), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨20, by decide⟩,20), (⟨5, by decide⟩,5), (⟨19, by decide⟩,19), (⟨6, by decide⟩,6), (⟨18, by decide⟩,18)]⟩
]
private theorem ramseyCells21Part70_checked :
    ramseyCellCheck 33 (3/10) (45/7) (129/5) (⟨0, by decide⟩ : Fin 21) (4311/170)
      ramseyCells21Part70 = true := by decide +kernel

private def ramseyCells21Part71 : List (RamseyCell 21) := [
  ⟨(1809/70), [(⟨17, by decide⟩,16), (⟨7, by decide⟩,6), (⟨16, by decide⟩,15), (⟨8, by decide⟩,7), (⟨1, by decide⟩,1), (⟨15, by decide⟩,14), (⟨9, by decide⟩,8), (⟨14, by decide⟩,13), (⟨10, by decide⟩,9), (⟨13, by decide⟩,12), (⟨11, by decide⟩,10), (⟨12, by decide⟩,11), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨20, by decide⟩,20), (⟨4, by decide⟩,4), (⟨19, by decide⟩,19), (⟨5, by decide⟩,5), (⟨18, by decide⟩,18), (⟨6, by decide⟩,6)]⟩,
  ⟨(207/8), [(⟨17, by decide⟩,16), (⟨7, by decide⟩,6), (⟨16, by decide⟩,15), (⟨8, by decide⟩,7), (⟨15, by decide⟩,14), (⟨1, by decide⟩,1), (⟨9, by decide⟩,8), (⟨14, by decide⟩,13), (⟨10, by decide⟩,9), (⟨13, by decide⟩,12), (⟨11, by decide⟩,10), (⟨12, by decide⟩,11), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨20, by decide⟩,20), (⟨4, by decide⟩,4), (⟨19, by decide⟩,19), (⟨5, by decide⟩,5), (⟨18, by decide⟩,18), (⟨6, by decide⟩,6)]⟩,
  ⟨(4413/170), [(⟨17, by decide⟩,16), (⟨7, by decide⟩,6), (⟨16, by decide⟩,15), (⟨8, by decide⟩,7), (⟨15, by decide⟩,14), (⟨9, by decide⟩,8), (⟨1, by decide⟩,1), (⟨14, by decide⟩,13), (⟨10, by decide⟩,9), (⟨13, by decide⟩,12), (⟨11, by decide⟩,10), (⟨12, by decide⟩,11), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨20, by decide⟩,20), (⟨4, by decide⟩,4), (⟨19, by decide⟩,19), (⟨5, by decide⟩,5), (⟨18, by decide⟩,18), (⟨6, by decide⟩,6)]⟩,
  ⟨(675/26), [(⟨7, by decide⟩,6), (⟨16, by decide⟩,15), (⟨8, by decide⟩,7), (⟨15, by decide⟩,14), (⟨9, by decide⟩,8), (⟨1, by decide⟩,1), (⟨14, by decide⟩,13), (⟨10, by decide⟩,9), (⟨13, by decide⟩,12), (⟨11, by decide⟩,10), (⟨12, by decide⟩,11), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨20, by decide⟩,20), (⟨4, by decide⟩,4), (⟨19, by decide⟩,19), (⟨5, by decide⟩,5), (⟨18, by decide⟩,18), (⟨6, by decide⟩,6), (⟨17, by decide⟩,17)]⟩,
  ⟨(781/30), [(⟨7, by decide⟩,6), (⟨16, by decide⟩,15), (⟨8, by decide⟩,7), (⟨15, by decide⟩,14), (⟨9, by decide⟩,8), (⟨14, by decide⟩,13), (⟨1, by decide⟩,1), (⟨10, by decide⟩,9), (⟨13, by decide⟩,12), (⟨11, by decide⟩,10), (⟨12, by decide⟩,11), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨20, by decide⟩,20), (⟨4, by decide⟩,4), (⟨19, by decide⟩,19), (⟨5, by decide⟩,5), (⟨18, by decide⟩,18), (⟨6, by decide⟩,6), (⟨17, by decide⟩,17)]⟩,
  ⟨(521/20), [(⟨7, by decide⟩,6), (⟨16, by decide⟩,15), (⟨8, by decide⟩,7), (⟨15, by decide⟩,14), (⟨9, by decide⟩,8), (⟨14, by decide⟩,13), (⟨10, by decide⟩,9), (⟨1, by decide⟩,1), (⟨13, by decide⟩,12), (⟨11, by decide⟩,10), (⟨12, by decide⟩,11), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨20, by decide⟩,20), (⟨4, by decide⟩,4), (⟨19, by decide⟩,19), (⟨5, by decide⟩,5), (⟨18, by decide⟩,18), (⟨6, by decide⟩,6), (⟨17, by decide⟩,17)]⟩,
  ⟨(261/10), [(⟨7, by decide⟩,6), (⟨16, by decide⟩,15), (⟨8, by decide⟩,7), (⟨15, by decide⟩,14), (⟨9, by decide⟩,8), (⟨14, by decide⟩,13), (⟨10, by decide⟩,9), (⟨13, by decide⟩,12), (⟨1, by decide⟩,1), (⟨11, by decide⟩,10), (⟨12, by decide⟩,11), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨20, by decide⟩,20), (⟨4, by decide⟩,4), (⟨19, by decide⟩,19), (⟨5, by decide⟩,5), (⟨18, by decide⟩,18), (⟨6, by decide⟩,6), (⟨17, by decide⟩,17)]⟩,
  ⟨(2091/80), [(⟨16, by decide⟩,15), (⟨7, by decide⟩,6), (⟨15, by decide⟩,14), (⟨8, by decide⟩,7), (⟨14, by decide⟩,13), (⟨9, by decide⟩,8), (⟨13, by decide⟩,12), (⟨10, by decide⟩,9), (⟨12, by decide⟩,11), (⟨11, by decide⟩,10), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨20, by decide⟩,20), (⟨3, by decide⟩,3), (⟨19, by decide⟩,19), (⟨4, by decide⟩,4), (⟨18, by decide⟩,18), (⟨5, by decide⟩,5), (⟨17, by decide⟩,17), (⟨6, by decide⟩,6)]⟩,
  ⟨(1833/70), [(⟨7, by decide⟩,6), (⟨15, by decide⟩,14), (⟨8, by decide⟩,7), (⟨14, by decide⟩,13), (⟨9, by decide⟩,8), (⟨13, by decide⟩,12), (⟨10, by decide⟩,9), (⟨12, by decide⟩,11), (⟨11, by decide⟩,10), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨20, by decide⟩,20), (⟨3, by decide⟩,3), (⟨19, by decide⟩,19), (⟨4, by decide⟩,4), (⟨18, by decide⟩,18), (⟨5, by decide⟩,5), (⟨17, by decide⟩,17), (⟨6, by decide⟩,6), (⟨16, by decide⟩,16)]⟩,
  ⟨(263/10), [(⟨15, by decide⟩,14), (⟨8, by decide⟩,7), (⟨14, by decide⟩,13), (⟨9, by decide⟩,8), (⟨13, by decide⟩,12), (⟨10, by decide⟩,9), (⟨12, by decide⟩,11), (⟨11, by decide⟩,10), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨20, by decide⟩,20), (⟨3, by decide⟩,3), (⟨19, by decide⟩,19), (⟨4, by decide⟩,4), (⟨18, by decide⟩,18), (⟨5, by decide⟩,5), (⟨17, by decide⟩,17), (⟨6, by decide⟩,6), (⟨16, by decide⟩,16), (⟨7, by decide⟩,7)]⟩
]
private theorem ramseyCells21Part71_checked :
    ramseyCellCheck 33 (3/10) (45/7) (263/10) (⟨0, by decide⟩ : Fin 21) (129/5)
      ramseyCells21Part71 = true := by decide +kernel

private def ramseyCells21Part72 : List (RamseyCell 21) := [
  ⟨(132/5), [(⟨8, by decide⟩,7), (⟨14, by decide⟩,13), (⟨9, by decide⟩,8), (⟨13, by decide⟩,12), (⟨10, by decide⟩,9), (⟨12, by decide⟩,11), (⟨11, by decide⟩,10), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨20, by decide⟩,20), (⟨3, by decide⟩,3), (⟨19, by decide⟩,19), (⟨4, by decide⟩,4), (⟨18, by decide⟩,18), (⟨5, by decide⟩,5), (⟨17, by decide⟩,17), (⟨6, by decide⟩,6), (⟨16, by decide⟩,16), (⟨7, by decide⟩,7), (⟨15, by decide⟩,15)]⟩,
  ⟨(1851/70), [(⟨14, by decide⟩,13), (⟨8, by decide⟩,7), (⟨13, by decide⟩,12), (⟨9, by decide⟩,8), (⟨12, by decide⟩,11), (⟨10, by decide⟩,9), (⟨11, by decide⟩,10), (⟨1, by decide⟩,1), (⟨20, by decide⟩,20), (⟨2, by decide⟩,2), (⟨19, by decide⟩,19), (⟨3, by decide⟩,3), (⟨18, by decide⟩,18), (⟨4, by decide⟩,4), (⟨17, by decide⟩,17), (⟨5, by decide⟩,5), (⟨16, by decide⟩,16), (⟨6, by decide⟩,6), (⟨15, by decide⟩,15), (⟨7, by decide⟩,7)]⟩,
  ⟨(1059/40), [(⟨8, by decide⟩,7), (⟨13, by decide⟩,12), (⟨9, by decide⟩,8), (⟨12, by decide⟩,11), (⟨10, by decide⟩,9), (⟨11, by decide⟩,10), (⟨1, by decide⟩,1), (⟨20, by decide⟩,20), (⟨2, by decide⟩,2), (⟨19, by decide⟩,19), (⟨3, by decide⟩,3), (⟨18, by decide⟩,18), (⟨4, by decide⟩,4), (⟨17, by decide⟩,17), (⟨5, by decide⟩,5), (⟨16, by decide⟩,16), (⟨6, by decide⟩,6), (⟨15, by decide⟩,15), (⟨7, by decide⟩,7), (⟨14, by decide⟩,14)]⟩,
  ⟨(3453/130), [(⟨13, by decide⟩,12), (⟨9, by decide⟩,8), (⟨12, by decide⟩,11), (⟨10, by decide⟩,9), (⟨11, by decide⟩,10), (⟨1, by decide⟩,1), (⟨20, by decide⟩,20), (⟨2, by decide⟩,2), (⟨19, by decide⟩,19), (⟨3, by decide⟩,3), (⟨18, by decide⟩,18), (⟨4, by decide⟩,4), (⟨17, by decide⟩,17), (⟨5, by decide⟩,5), (⟨16, by decide⟩,16), (⟨6, by decide⟩,6), (⟨15, by decide⟩,15), (⟨7, by decide⟩,7), (⟨14, by decide⟩,14), (⟨8, by decide⟩,8)]⟩,
  ⟨(799/30), [(⟨9, by decide⟩,8), (⟨12, by decide⟩,11), (⟨10, by decide⟩,9), (⟨11, by decide⟩,10), (⟨1, by decide⟩,1), (⟨20, by decide⟩,20), (⟨2, by decide⟩,2), (⟨19, by decide⟩,19), (⟨3, by decide⟩,3), (⟨18, by decide⟩,18), (⟨4, by decide⟩,4), (⟨17, by decide⟩,17), (⟨5, by decide⟩,5), (⟨16, by decide⟩,16), (⟨6, by decide⟩,6), (⟨15, by decide⟩,15), (⟨7, by decide⟩,7), (⟨14, by decide⟩,14), (⟨8, by decide⟩,8), (⟨13, by decide⟩,13)]⟩,
  ⟨(533/20), [(⟨12, by decide⟩,11), (⟨10, by decide⟩,9), (⟨11, by decide⟩,10), (⟨1, by decide⟩,1), (⟨20, by decide⟩,20), (⟨2, by decide⟩,2), (⟨19, by decide⟩,19), (⟨3, by decide⟩,3), (⟨18, by decide⟩,18), (⟨4, by decide⟩,4), (⟨17, by decide⟩,17), (⟨5, by decide⟩,5), (⟨16, by decide⟩,16), (⟨6, by decide⟩,6), (⟨15, by decide⟩,15), (⟨7, by decide⟩,7), (⟨14, by decide⟩,14), (⟨8, by decide⟩,8), (⟨13, by decide⟩,13), (⟨9, by decide⟩,9)]⟩,
  ⟨(267/10), [(⟨10, by decide⟩,9), (⟨11, by decide⟩,10), (⟨1, by decide⟩,1), (⟨20, by decide⟩,20), (⟨2, by decide⟩,2), (⟨19, by decide⟩,19), (⟨3, by decide⟩,3), (⟨18, by decide⟩,18), (⟨4, by decide⟩,4), (⟨17, by decide⟩,17), (⟨5, by decide⟩,5), (⟨16, by decide⟩,16), (⟨6, by decide⟩,6), (⟨15, by decide⟩,15), (⟨7, by decide⟩,7), (⟨14, by decide⟩,14), (⟨8, by decide⟩,8), (⟨13, by decide⟩,13), (⟨9, by decide⟩,9), (⟨12, by decide⟩,12)]⟩,
  ⟨27, [(⟨20, by decide⟩,20), (⟨1, by decide⟩,1), (⟨19, by decide⟩,19), (⟨2, by decide⟩,2), (⟨18, by decide⟩,18), (⟨3, by decide⟩,3), (⟨17, by decide⟩,17), (⟨4, by decide⟩,4), (⟨16, by decide⟩,16), (⟨5, by decide⟩,5), (⟨15, by decide⟩,15), (⟨6, by decide⟩,6), (⟨14, by decide⟩,14), (⟨7, by decide⟩,7), (⟨13, by decide⟩,13), (⟨8, by decide⟩,8), (⟨12, by decide⟩,12), (⟨9, by decide⟩,9), (⟨11, by decide⟩,11), (⟨10, by decide⟩,10)]⟩,
  ⟨(273/10), [(⟨19, by decide⟩,19), (⟨1, by decide⟩,1), (⟨18, by decide⟩,18), (⟨2, by decide⟩,2), (⟨17, by decide⟩,17), (⟨3, by decide⟩,3), (⟨16, by decide⟩,16), (⟨4, by decide⟩,4), (⟨15, by decide⟩,15), (⟨5, by decide⟩,5), (⟨14, by decide⟩,14), (⟨6, by decide⟩,6), (⟨13, by decide⟩,13), (⟨7, by decide⟩,7), (⟨12, by decide⟩,12), (⟨8, by decide⟩,8), (⟨11, by decide⟩,11), (⟨9, by decide⟩,9), (⟨10, by decide⟩,10), (⟨20, by decide⟩,21)]⟩,
  ⟨(547/20), [(⟨18, by decide⟩,18), (⟨1, by decide⟩,1), (⟨17, by decide⟩,17), (⟨2, by decide⟩,2), (⟨16, by decide⟩,16), (⟨3, by decide⟩,3), (⟨15, by decide⟩,15), (⟨4, by decide⟩,4), (⟨14, by decide⟩,14), (⟨5, by decide⟩,5), (⟨13, by decide⟩,13), (⟨6, by decide⟩,6), (⟨12, by decide⟩,12), (⟨7, by decide⟩,7), (⟨11, by decide⟩,11), (⟨8, by decide⟩,8), (⟨20, by decide⟩,21), (⟨10, by decide⟩,10), (⟨9, by decide⟩,9), (⟨19, by decide⟩,20)]⟩
]
private theorem ramseyCells21Part72_checked :
    ramseyCellCheck 33 (3/10) (45/7) (547/20) (⟨0, by decide⟩ : Fin 21) (263/10)
      ramseyCells21Part72 = true := by decide +kernel

private def ramseyCells21Part73 : List (RamseyCell 21) := [
  ⟨(821/30), [(⟨18, by decide⟩,18), (⟨1, by decide⟩,1), (⟨17, by decide⟩,17), (⟨2, by decide⟩,2), (⟨16, by decide⟩,16), (⟨3, by decide⟩,3), (⟨15, by decide⟩,15), (⟨4, by decide⟩,4), (⟨14, by decide⟩,14), (⟨5, by decide⟩,5), (⟨13, by decide⟩,13), (⟨6, by decide⟩,6), (⟨12, by decide⟩,12), (⟨7, by decide⟩,7), (⟨11, by decide⟩,11), (⟨20, by decide⟩,21), (⟨8, by decide⟩,8), (⟨10, by decide⟩,10), (⟨9, by decide⟩,9), (⟨19, by decide⟩,20)]⟩,
  ⟨(3567/130), [(⟨18, by decide⟩,18), (⟨1, by decide⟩,1), (⟨17, by decide⟩,17), (⟨2, by decide⟩,2), (⟨16, by decide⟩,16), (⟨3, by decide⟩,3), (⟨15, by decide⟩,15), (⟨4, by decide⟩,4), (⟨14, by decide⟩,14), (⟨5, by decide⟩,5), (⟨13, by decide⟩,13), (⟨6, by decide⟩,6), (⟨12, by decide⟩,12), (⟨7, by decide⟩,7), (⟨20, by decide⟩,21), (⟨11, by decide⟩,11), (⟨8, by decide⟩,8), (⟨10, by decide⟩,10), (⟨9, by decide⟩,9), (⟨19, by decide⟩,20)]⟩,
  ⟨(1101/40), [(⟨18, by decide⟩,18), (⟨1, by decide⟩,1), (⟨17, by decide⟩,17), (⟨2, by decide⟩,2), (⟨16, by decide⟩,16), (⟨3, by decide⟩,3), (⟨15, by decide⟩,15), (⟨4, by decide⟩,4), (⟨14, by decide⟩,14), (⟨5, by decide⟩,5), (⟨13, by decide⟩,13), (⟨6, by decide⟩,6), (⟨12, by decide⟩,12), (⟨20, by decide⟩,21), (⟨7, by decide⟩,7), (⟨11, by decide⟩,11), (⟨8, by decide⟩,8), (⟨10, by decide⟩,10), (⟨9, by decide⟩,9), (⟨19, by decide⟩,20)]⟩,
  ⟨(1929/70), [(⟨18, by decide⟩,18), (⟨1, by decide⟩,1), (⟨17, by decide⟩,17), (⟨2, by decide⟩,2), (⟨16, by decide⟩,16), (⟨3, by decide⟩,3), (⟨15, by decide⟩,15), (⟨4, by decide⟩,4), (⟨14, by decide⟩,14), (⟨5, by decide⟩,5), (⟨13, by decide⟩,13), (⟨6, by decide⟩,6), (⟨20, by decide⟩,21), (⟨12, by decide⟩,12), (⟨7, by decide⟩,7), (⟨11, by decide⟩,11), (⟨8, by decide⟩,8), (⟨10, by decide⟩,10), (⟨9, by decide⟩,9), (⟨19, by decide⟩,20)]⟩,
  ⟨(138/5), [(⟨18, by decide⟩,18), (⟨1, by decide⟩,1), (⟨17, by decide⟩,17), (⟨2, by decide⟩,2), (⟨16, by decide⟩,16), (⟨3, by decide⟩,3), (⟨15, by decide⟩,15), (⟨4, by decide⟩,4), (⟨14, by decide⟩,14), (⟨5, by decide⟩,5), (⟨13, by decide⟩,13), (⟨20, by decide⟩,21), (⟨6, by decide⟩,6), (⟨12, by decide⟩,12), (⟨7, by decide⟩,7), (⟨11, by decide⟩,11), (⟨8, by decide⟩,8), (⟨10, by decide⟩,10), (⟨9, by decide⟩,9), (⟨19, by decide⟩,20)]⟩,
  ⟨(277/10), [(⟨17, by decide⟩,17), (⟨1, by decide⟩,1), (⟨16, by decide⟩,16), (⟨2, by decide⟩,2), (⟨15, by decide⟩,15), (⟨3, by decide⟩,3), (⟨14, by decide⟩,14), (⟨4, by decide⟩,4), (⟨13, by decide⟩,13), (⟨5, by decide⟩,5), (⟨20, by decide⟩,21), (⟨12, by decide⟩,12), (⟨6, by decide⟩,6), (⟨11, by decide⟩,11), (⟨7, by decide⟩,7), (⟨10, by decide⟩,10), (⟨8, by decide⟩,8), (⟨9, by decide⟩,9), (⟨19, by decide⟩,20), (⟨18, by decide⟩,19)]⟩,
  ⟨(1947/70), [(⟨17, by decide⟩,17), (⟨1, by decide⟩,1), (⟨16, by decide⟩,16), (⟨2, by decide⟩,2), (⟨15, by decide⟩,15), (⟨3, by decide⟩,3), (⟨14, by decide⟩,14), (⟨4, by decide⟩,4), (⟨13, by decide⟩,13), (⟨20, by decide⟩,21), (⟨5, by decide⟩,5), (⟨12, by decide⟩,12), (⟨6, by decide⟩,6), (⟨11, by decide⟩,11), (⟨7, by decide⟩,7), (⟨10, by decide⟩,10), (⟨8, by decide⟩,8), (⟨9, by decide⟩,9), (⟨19, by decide⟩,20), (⟨18, by decide⟩,19)]⟩,
  ⟨(2229/80), [(⟨17, by decide⟩,17), (⟨1, by decide⟩,1), (⟨16, by decide⟩,16), (⟨2, by decide⟩,2), (⟨15, by decide⟩,15), (⟨3, by decide⟩,3), (⟨14, by decide⟩,14), (⟨4, by decide⟩,4), (⟨20, by decide⟩,21), (⟨13, by decide⟩,13), (⟨5, by decide⟩,5), (⟨12, by decide⟩,12), (⟨6, by decide⟩,6), (⟨11, by decide⟩,11), (⟨7, by decide⟩,7), (⟨10, by decide⟩,10), (⟨8, by decide⟩,8), (⟨9, by decide⟩,9), (⟨19, by decide⟩,20), (⟨18, by decide⟩,19)]⟩,
  ⟨(279/10), [(⟨17, by decide⟩,17), (⟨1, by decide⟩,1), (⟨16, by decide⟩,16), (⟨2, by decide⟩,2), (⟨15, by decide⟩,15), (⟨3, by decide⟩,3), (⟨14, by decide⟩,14), (⟨20, by decide⟩,21), (⟨4, by decide⟩,4), (⟨13, by decide⟩,13), (⟨5, by decide⟩,5), (⟨12, by decide⟩,12), (⟨6, by decide⟩,6), (⟨11, by decide⟩,11), (⟨7, by decide⟩,7), (⟨10, by decide⟩,10), (⟨8, by decide⟩,8), (⟨9, by decide⟩,9), (⟨19, by decide⟩,20), (⟨18, by decide⟩,19)]⟩,
  ⟨(559/20), [(⟨16, by decide⟩,16), (⟨1, by decide⟩,1), (⟨15, by decide⟩,15), (⟨2, by decide⟩,2), (⟨14, by decide⟩,14), (⟨3, by decide⟩,3), (⟨20, by decide⟩,21), (⟨13, by decide⟩,13), (⟨4, by decide⟩,4), (⟨12, by decide⟩,12), (⟨5, by decide⟩,5), (⟨11, by decide⟩,11), (⟨6, by decide⟩,6), (⟨10, by decide⟩,10), (⟨7, by decide⟩,7), (⟨19, by decide⟩,20), (⟨9, by decide⟩,9), (⟨8, by decide⟩,8), (⟨18, by decide⟩,19), (⟨17, by decide⟩,18)]⟩
]
private theorem ramseyCells21Part73_checked :
    ramseyCellCheck 33 (3/10) (45/7) (559/20) (⟨0, by decide⟩ : Fin 21) (547/20)
      ramseyCells21Part73 = true := by decide +kernel

private def ramseyCells21Part74 : List (RamseyCell 21) := [
  ⟨(839/30), [(⟨16, by decide⟩,16), (⟨1, by decide⟩,1), (⟨15, by decide⟩,15), (⟨2, by decide⟩,2), (⟨14, by decide⟩,14), (⟨3, by decide⟩,3), (⟨20, by decide⟩,21), (⟨13, by decide⟩,13), (⟨4, by decide⟩,4), (⟨12, by decide⟩,12), (⟨5, by decide⟩,5), (⟨11, by decide⟩,11), (⟨6, by decide⟩,6), (⟨10, by decide⟩,10), (⟨19, by decide⟩,20), (⟨7, by decide⟩,7), (⟨9, by decide⟩,9), (⟨8, by decide⟩,8), (⟨18, by decide⟩,19), (⟨17, by decide⟩,18)]⟩,
  ⟨(729/26), [(⟨16, by decide⟩,16), (⟨1, by decide⟩,1), (⟨15, by decide⟩,15), (⟨2, by decide⟩,2), (⟨14, by decide⟩,14), (⟨3, by decide⟩,3), (⟨20, by decide⟩,21), (⟨13, by decide⟩,13), (⟨4, by decide⟩,4), (⟨12, by decide⟩,12), (⟨5, by decide⟩,5), (⟨11, by decide⟩,11), (⟨6, by decide⟩,6), (⟨19, by decide⟩,20), (⟨10, by decide⟩,10), (⟨7, by decide⟩,7), (⟨9, by decide⟩,9), (⟨8, by decide⟩,8), (⟨18, by decide⟩,19), (⟨17, by decide⟩,18)]⟩,
  ⟨(4767/170), [(⟨16, by decide⟩,16), (⟨1, by decide⟩,1), (⟨15, by decide⟩,15), (⟨2, by decide⟩,2), (⟨14, by decide⟩,14), (⟨3, by decide⟩,3), (⟨20, by decide⟩,21), (⟨13, by decide⟩,13), (⟨4, by decide⟩,4), (⟨12, by decide⟩,12), (⟨5, by decide⟩,5), (⟨11, by decide⟩,11), (⟨19, by decide⟩,20), (⟨6, by decide⟩,6), (⟨10, by decide⟩,10), (⟨7, by decide⟩,7), (⟨9, by decide⟩,9), (⟨8, by decide⟩,8), (⟨18, by decide⟩,19), (⟨17, by decide⟩,18)]⟩,
  ⟨(225/8), [(⟨16, by decide⟩,16), (⟨1, by decide⟩,1), (⟨15, by decide⟩,15), (⟨2, by decide⟩,2), (⟨14, by decide⟩,14), (⟨20, by decide⟩,21), (⟨3, by decide⟩,3), (⟨13, by decide⟩,13), (⟨4, by decide⟩,4), (⟨12, by decide⟩,12), (⟨5, by decide⟩,5), (⟨11, by decide⟩,11), (⟨19, by decide⟩,20), (⟨6, by decide⟩,6), (⟨10, by decide⟩,10), (⟨7, by decide⟩,7), (⟨9, by decide⟩,9), (⟨8, by decide⟩,8), (⟨18, by decide⟩,19), (⟨17, by decide⟩,18)]⟩,
  ⟨(1971/70), [(⟨16, by decide⟩,16), (⟨1, by decide⟩,1), (⟨15, by decide⟩,15), (⟨2, by decide⟩,2), (⟨14, by decide⟩,14), (⟨20, by decide⟩,21), (⟨3, by decide⟩,3), (⟨13, by decide⟩,13), (⟨4, by decide⟩,4), (⟨12, by decide⟩,12), (⟨5, by decide⟩,5), (⟨19, by decide⟩,20), (⟨11, by decide⟩,11), (⟨6, by decide⟩,6), (⟨10, by decide⟩,10), (⟨7, by decide⟩,7), (⟨9, by decide⟩,9), (⟨8, by decide⟩,8), (⟨18, by decide⟩,19), (⟨17, by decide⟩,18)]⟩,
  ⟨(141/5), [(⟨16, by decide⟩,16), (⟨1, by decide⟩,1), (⟨15, by decide⟩,15), (⟨2, by decide⟩,2), (⟨14, by decide⟩,14), (⟨20, by decide⟩,21), (⟨3, by decide⟩,3), (⟨13, by decide⟩,13), (⟨4, by decide⟩,4), (⟨12, by decide⟩,12), (⟨19, by decide⟩,20), (⟨5, by decide⟩,5), (⟨11, by decide⟩,11), (⟨6, by decide⟩,6), (⟨10, by decide⟩,10), (⟨7, by decide⟩,7), (⟨9, by decide⟩,9), (⟨8, by decide⟩,8), (⟨18, by decide⟩,19), (⟨17, by decide⟩,18)]⟩,
  ⟨(847/30), [(⟨15, by decide⟩,15), (⟨1, by decide⟩,1), (⟨14, by decide⟩,14), (⟨2, by decide⟩,2), (⟨20, by decide⟩,21), (⟨13, by decide⟩,13), (⟨3, by decide⟩,3), (⟨12, by decide⟩,12), (⟨4, by decide⟩,4), (⟨19, by decide⟩,20), (⟨11, by decide⟩,11), (⟨5, by decide⟩,5), (⟨10, by decide⟩,10), (⟨6, by decide⟩,6), (⟨9, by decide⟩,9), (⟨7, by decide⟩,7), (⟨8, by decide⟩,8), (⟨18, by decide⟩,19), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17)]⟩,
  ⟨(283/10), [(⟨15, by decide⟩,15), (⟨1, by decide⟩,1), (⟨14, by decide⟩,14), (⟨20, by decide⟩,21), (⟨2, by decide⟩,2), (⟨13, by decide⟩,13), (⟨3, by decide⟩,3), (⟨12, by decide⟩,12), (⟨4, by decide⟩,4), (⟨19, by decide⟩,20), (⟨11, by decide⟩,11), (⟨5, by decide⟩,5), (⟨10, by decide⟩,10), (⟨6, by decide⟩,6), (⟨9, by decide⟩,9), (⟨7, by decide⟩,7), (⟨8, by decide⟩,8), (⟨18, by decide⟩,19), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17)]⟩,
  ⟨(1989/70), [(⟨15, by decide⟩,15), (⟨1, by decide⟩,1), (⟨20, by decide⟩,21), (⟨14, by decide⟩,14), (⟨2, by decide⟩,2), (⟨13, by decide⟩,13), (⟨3, by decide⟩,3), (⟨12, by decide⟩,12), (⟨19, by decide⟩,20), (⟨4, by decide⟩,4), (⟨11, by decide⟩,11), (⟨5, by decide⟩,5), (⟨10, by decide⟩,10), (⟨6, by decide⟩,6), (⟨9, by decide⟩,9), (⟨7, by decide⟩,7), (⟨8, by decide⟩,8), (⟨18, by decide⟩,19), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17)]⟩,
  ⟨(5403/190), [(⟨15, by decide⟩,15), (⟨1, by decide⟩,1), (⟨20, by decide⟩,21), (⟨14, by decide⟩,14), (⟨2, by decide⟩,2), (⟨13, by decide⟩,13), (⟨3, by decide⟩,3), (⟨19, by decide⟩,20), (⟨12, by decide⟩,12), (⟨4, by decide⟩,4), (⟨11, by decide⟩,11), (⟨5, by decide⟩,5), (⟨10, by decide⟩,10), (⟨6, by decide⟩,6), (⟨9, by decide⟩,9), (⟨7, by decide⟩,7), (⟨8, by decide⟩,8), (⟨18, by decide⟩,19), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17)]⟩
]
private theorem ramseyCells21Part74_checked :
    ramseyCellCheck 33 (3/10) (45/7) (5403/190) (⟨0, by decide⟩ : Fin 21) (559/20)
      ramseyCells21Part74 = true := by decide +kernel

private def ramseyCells21Part75 : List (RamseyCell 21) := [
  ⟨(2277/80), [(⟨15, by decide⟩,15), (⟨20, by decide⟩,21), (⟨1, by decide⟩,1), (⟨14, by decide⟩,14), (⟨2, by decide⟩,2), (⟨13, by decide⟩,13), (⟨3, by decide⟩,3), (⟨19, by decide⟩,20), (⟨12, by decide⟩,12), (⟨4, by decide⟩,4), (⟨11, by decide⟩,11), (⟨5, by decide⟩,5), (⟨10, by decide⟩,10), (⟨6, by decide⟩,6), (⟨9, by decide⟩,9), (⟨7, by decide⟩,7), (⟨8, by decide⟩,8), (⟨18, by decide⟩,19), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17)]⟩,
  ⟨(57/2), [(⟨15, by decide⟩,15), (⟨20, by decide⟩,21), (⟨1, by decide⟩,1), (⟨14, by decide⟩,14), (⟨2, by decide⟩,2), (⟨13, by decide⟩,13), (⟨19, by decide⟩,20), (⟨3, by decide⟩,3), (⟨12, by decide⟩,12), (⟨4, by decide⟩,4), (⟨11, by decide⟩,11), (⟨5, by decide⟩,5), (⟨10, by decide⟩,10), (⟨6, by decide⟩,6), (⟨9, by decide⟩,9), (⟨7, by decide⟩,7), (⟨8, by decide⟩,8), (⟨18, by decide⟩,19), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17)]⟩,
  ⟨(571/20), [(⟨20, by decide⟩,21), (⟨14, by decide⟩,14), (⟨1, by decide⟩,1), (⟨13, by decide⟩,13), (⟨2, by decide⟩,2), (⟨19, by decide⟩,20), (⟨12, by decide⟩,12), (⟨3, by decide⟩,3), (⟨11, by decide⟩,11), (⟨4, by decide⟩,4), (⟨10, by decide⟩,10), (⟨5, by decide⟩,5), (⟨9, by decide⟩,9), (⟨6, by decide⟩,6), (⟨18, by decide⟩,19), (⟨8, by decide⟩,8), (⟨7, by decide⟩,7), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17), (⟨15, by decide⟩,16)]⟩,
  ⟨(857/30), [(⟨20, by decide⟩,21), (⟨14, by decide⟩,14), (⟨1, by decide⟩,1), (⟨13, by decide⟩,13), (⟨2, by decide⟩,2), (⟨19, by decide⟩,20), (⟨12, by decide⟩,12), (⟨3, by decide⟩,3), (⟨11, by decide⟩,11), (⟨4, by decide⟩,4), (⟨10, by decide⟩,10), (⟨5, by decide⟩,5), (⟨9, by decide⟩,9), (⟨18, by decide⟩,19), (⟨6, by decide⟩,6), (⟨8, by decide⟩,8), (⟨7, by decide⟩,7), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17), (⟨15, by decide⟩,16)]⟩,
  ⟨(3723/130), [(⟨20, by decide⟩,21), (⟨14, by decide⟩,14), (⟨1, by decide⟩,1), (⟨13, by decide⟩,13), (⟨2, by decide⟩,2), (⟨19, by decide⟩,20), (⟨12, by decide⟩,12), (⟨3, by decide⟩,3), (⟨11, by decide⟩,11), (⟨4, by decide⟩,4), (⟨10, by decide⟩,10), (⟨5, by decide⟩,5), (⟨18, by decide⟩,19), (⟨9, by decide⟩,9), (⟨6, by decide⟩,6), (⟨8, by decide⟩,8), (⟨7, by decide⟩,7), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17), (⟨15, by decide⟩,16)]⟩,
  ⟨(4869/170), [(⟨20, by decide⟩,21), (⟨14, by decide⟩,14), (⟨1, by decide⟩,1), (⟨13, by decide⟩,13), (⟨2, by decide⟩,2), (⟨19, by decide⟩,20), (⟨12, by decide⟩,12), (⟨3, by decide⟩,3), (⟨11, by decide⟩,11), (⟨4, by decide⟩,4), (⟨10, by decide⟩,10), (⟨18, by decide⟩,19), (⟨5, by decide⟩,5), (⟨9, by decide⟩,9), (⟨6, by decide⟩,6), (⟨8, by decide⟩,8), (⟨7, by decide⟩,7), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17), (⟨15, by decide⟩,16)]⟩,
  ⟨(573/20), [(⟨20, by decide⟩,21), (⟨14, by decide⟩,14), (⟨1, by decide⟩,1), (⟨13, by decide⟩,13), (⟨19, by decide⟩,20), (⟨2, by decide⟩,2), (⟨12, by decide⟩,12), (⟨3, by decide⟩,3), (⟨11, by decide⟩,11), (⟨4, by decide⟩,4), (⟨10, by decide⟩,10), (⟨18, by decide⟩,19), (⟨5, by decide⟩,5), (⟨9, by decide⟩,9), (⟨6, by decide⟩,6), (⟨8, by decide⟩,8), (⟨7, by decide⟩,7), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17), (⟨15, by decide⟩,16)]⟩,
  ⟨(1149/40), [(⟨14, by decide⟩,14), (⟨1, by decide⟩,1), (⟨13, by decide⟩,13), (⟨19, by decide⟩,20), (⟨2, by decide⟩,2), (⟨12, by decide⟩,12), (⟨3, by decide⟩,3), (⟨11, by decide⟩,11), (⟨4, by decide⟩,4), (⟨10, by decide⟩,10), (⟨18, by decide⟩,19), (⟨5, by decide⟩,5), (⟨9, by decide⟩,9), (⟨6, by decide⟩,6), (⟨8, by decide⟩,8), (⟨7, by decide⟩,7), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17), (⟨15, by decide⟩,16), (⟨20, by decide⟩,22)]⟩,
  ⟨(2013/70), [(⟨14, by decide⟩,14), (⟨1, by decide⟩,1), (⟨13, by decide⟩,13), (⟨19, by decide⟩,20), (⟨2, by decide⟩,2), (⟨12, by decide⟩,12), (⟨3, by decide⟩,3), (⟨11, by decide⟩,11), (⟨4, by decide⟩,4), (⟨18, by decide⟩,19), (⟨10, by decide⟩,10), (⟨5, by decide⟩,5), (⟨9, by decide⟩,9), (⟨6, by decide⟩,6), (⟨8, by decide⟩,8), (⟨7, by decide⟩,7), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17), (⟨15, by decide⟩,16), (⟨20, by decide⟩,22)]⟩,
  ⟨(144/5), [(⟨14, by decide⟩,14), (⟨1, by decide⟩,1), (⟨13, by decide⟩,13), (⟨19, by decide⟩,20), (⟨2, by decide⟩,2), (⟨12, by decide⟩,12), (⟨3, by decide⟩,3), (⟨11, by decide⟩,11), (⟨18, by decide⟩,19), (⟨4, by decide⟩,4), (⟨10, by decide⟩,10), (⟨5, by decide⟩,5), (⟨9, by decide⟩,9), (⟨6, by decide⟩,6), (⟨8, by decide⟩,8), (⟨7, by decide⟩,7), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17), (⟨15, by decide⟩,16), (⟨20, by decide⟩,22)]⟩
]
private theorem ramseyCells21Part75_checked :
    ramseyCellCheck 33 (3/10) (45/7) (144/5) (⟨0, by decide⟩ : Fin 21) (5403/190)
      ramseyCells21Part75 = true := by decide +kernel

private def ramseyCells21Part76 : List (RamseyCell 21) := [
  ⟨(173/6), [(⟨13, by decide⟩,13), (⟨1, by decide⟩,1), (⟨19, by decide⟩,20), (⟨12, by decide⟩,12), (⟨2, by decide⟩,2), (⟨11, by decide⟩,11), (⟨3, by decide⟩,3), (⟨18, by decide⟩,19), (⟨10, by decide⟩,10), (⟨4, by decide⟩,4), (⟨9, by decide⟩,9), (⟨5, by decide⟩,5), (⟨8, by decide⟩,8), (⟨6, by decide⟩,6), (⟨7, by decide⟩,7), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17), (⟨15, by decide⟩,16), (⟨20, by decide⟩,22), (⟨14, by decide⟩,15)]⟩,
  ⟨(289/10), [(⟨13, by decide⟩,13), (⟨19, by decide⟩,20), (⟨1, by decide⟩,1), (⟨12, by decide⟩,12), (⟨2, by decide⟩,2), (⟨11, by decide⟩,11), (⟨3, by decide⟩,3), (⟨18, by decide⟩,19), (⟨10, by decide⟩,10), (⟨4, by decide⟩,4), (⟨9, by decide⟩,9), (⟨5, by decide⟩,5), (⟨8, by decide⟩,8), (⟨6, by decide⟩,6), (⟨7, by decide⟩,7), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17), (⟨15, by decide⟩,16), (⟨20, by decide⟩,22), (⟨14, by decide⟩,15)]⟩,
  ⟨(2031/70), [(⟨19, by decide⟩,20), (⟨13, by decide⟩,13), (⟨1, by decide⟩,1), (⟨12, by decide⟩,12), (⟨2, by decide⟩,2), (⟨11, by decide⟩,11), (⟨18, by decide⟩,19), (⟨3, by decide⟩,3), (⟨10, by decide⟩,10), (⟨4, by decide⟩,4), (⟨9, by decide⟩,9), (⟨5, by decide⟩,5), (⟨8, by decide⟩,8), (⟨6, by decide⟩,6), (⟨7, by decide⟩,7), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17), (⟨15, by decide⟩,16), (⟨20, by decide⟩,22), (⟨14, by decide⟩,15)]⟩,
  ⟨(5517/190), [(⟨19, by decide⟩,20), (⟨13, by decide⟩,13), (⟨1, by decide⟩,1), (⟨12, by decide⟩,12), (⟨2, by decide⟩,2), (⟨18, by decide⟩,19), (⟨11, by decide⟩,11), (⟨3, by decide⟩,3), (⟨10, by decide⟩,10), (⟨4, by decide⟩,4), (⟨9, by decide⟩,9), (⟨5, by decide⟩,5), (⟨8, by decide⟩,8), (⟨6, by decide⟩,6), (⟨7, by decide⟩,7), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17), (⟨15, by decide⟩,16), (⟨20, by decide⟩,22), (⟨14, by decide⟩,15)]⟩,
  ⟨(465/16), [(⟨13, by decide⟩,13), (⟨1, by decide⟩,1), (⟨12, by decide⟩,12), (⟨2, by decide⟩,2), (⟨18, by decide⟩,19), (⟨11, by decide⟩,11), (⟨3, by decide⟩,3), (⟨10, by decide⟩,10), (⟨4, by decide⟩,4), (⟨9, by decide⟩,9), (⟨5, by decide⟩,5), (⟨8, by decide⟩,8), (⟨6, by decide⟩,6), (⟨7, by decide⟩,7), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17), (⟨15, by decide⟩,16), (⟨20, by decide⟩,22), (⟨14, by decide⟩,15), (⟨19, by decide⟩,21)]⟩,
  ⟨(291/10), [(⟨13, by decide⟩,13), (⟨1, by decide⟩,1), (⟨12, by decide⟩,12), (⟨18, by decide⟩,19), (⟨2, by decide⟩,2), (⟨11, by decide⟩,11), (⟨3, by decide⟩,3), (⟨10, by decide⟩,10), (⟨4, by decide⟩,4), (⟨9, by decide⟩,9), (⟨5, by decide⟩,5), (⟨8, by decide⟩,8), (⟨6, by decide⟩,6), (⟨7, by decide⟩,7), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17), (⟨15, by decide⟩,16), (⟨20, by decide⟩,22), (⟨14, by decide⟩,15), (⟨19, by decide⟩,21)]⟩,
  ⟨(583/20), [(⟨12, by decide⟩,12), (⟨1, by decide⟩,1), (⟨18, by decide⟩,19), (⟨11, by decide⟩,11), (⟨2, by decide⟩,2), (⟨10, by decide⟩,10), (⟨3, by decide⟩,3), (⟨9, by decide⟩,9), (⟨4, by decide⟩,4), (⟨8, by decide⟩,8), (⟨5, by decide⟩,5), (⟨17, by decide⟩,18), (⟨7, by decide⟩,7), (⟨6, by decide⟩,6), (⟨16, by decide⟩,17), (⟨20, by decide⟩,22), (⟨15, by decide⟩,16), (⟨14, by decide⟩,15), (⟨19, by decide⟩,21), (⟨13, by decide⟩,14)]⟩,
  ⟨(175/6), [(⟨12, by decide⟩,12), (⟨1, by decide⟩,1), (⟨18, by decide⟩,19), (⟨11, by decide⟩,11), (⟨2, by decide⟩,2), (⟨10, by decide⟩,10), (⟨3, by decide⟩,3), (⟨9, by decide⟩,9), (⟨4, by decide⟩,4), (⟨8, by decide⟩,8), (⟨17, by decide⟩,18), (⟨5, by decide⟩,5), (⟨7, by decide⟩,7), (⟨6, by decide⟩,6), (⟨16, by decide⟩,17), (⟨20, by decide⟩,22), (⟨15, by decide⟩,16), (⟨14, by decide⟩,15), (⟨19, by decide⟩,21), (⟨13, by decide⟩,14)]⟩,
  ⟨(3801/130), [(⟨12, by decide⟩,12), (⟨1, by decide⟩,1), (⟨18, by decide⟩,19), (⟨11, by decide⟩,11), (⟨2, by decide⟩,2), (⟨10, by decide⟩,10), (⟨3, by decide⟩,3), (⟨9, by decide⟩,9), (⟨4, by decide⟩,4), (⟨17, by decide⟩,18), (⟨8, by decide⟩,8), (⟨5, by decide⟩,5), (⟨7, by decide⟩,7), (⟨6, by decide⟩,6), (⟨16, by decide⟩,17), (⟨20, by decide⟩,22), (⟨15, by decide⟩,16), (⟨14, by decide⟩,15), (⟨19, by decide⟩,21), (⟨13, by decide⟩,14)]⟩,
  ⟨(4971/170), [(⟨12, by decide⟩,12), (⟨1, by decide⟩,1), (⟨18, by decide⟩,19), (⟨11, by decide⟩,11), (⟨2, by decide⟩,2), (⟨10, by decide⟩,10), (⟨3, by decide⟩,3), (⟨9, by decide⟩,9), (⟨17, by decide⟩,18), (⟨4, by decide⟩,4), (⟨8, by decide⟩,8), (⟨5, by decide⟩,5), (⟨7, by decide⟩,7), (⟨6, by decide⟩,6), (⟨16, by decide⟩,17), (⟨20, by decide⟩,22), (⟨15, by decide⟩,16), (⟨14, by decide⟩,15), (⟨19, by decide⟩,21), (⟨13, by decide⟩,14)]⟩
]
private theorem ramseyCells21Part76_checked :
    ramseyCellCheck 33 (3/10) (45/7) (4971/170) (⟨0, by decide⟩ : Fin 21) (144/5)
      ramseyCells21Part76 = true := by decide +kernel

private def ramseyCells21Part77 : List (RamseyCell 21) := [
  ⟨(1173/40), [(⟨12, by decide⟩,12), (⟨18, by decide⟩,19), (⟨1, by decide⟩,1), (⟨11, by decide⟩,11), (⟨2, by decide⟩,2), (⟨10, by decide⟩,10), (⟨3, by decide⟩,3), (⟨9, by decide⟩,9), (⟨17, by decide⟩,18), (⟨4, by decide⟩,4), (⟨8, by decide⟩,8), (⟨5, by decide⟩,5), (⟨7, by decide⟩,7), (⟨6, by decide⟩,6), (⟨16, by decide⟩,17), (⟨20, by decide⟩,22), (⟨15, by decide⟩,16), (⟨14, by decide⟩,15), (⟨19, by decide⟩,21), (⟨13, by decide⟩,14)]⟩,
  ⟨(411/14), [(⟨12, by decide⟩,12), (⟨18, by decide⟩,19), (⟨1, by decide⟩,1), (⟨11, by decide⟩,11), (⟨2, by decide⟩,2), (⟨10, by decide⟩,10), (⟨3, by decide⟩,3), (⟨17, by decide⟩,18), (⟨9, by decide⟩,9), (⟨4, by decide⟩,4), (⟨8, by decide⟩,8), (⟨5, by decide⟩,5), (⟨7, by decide⟩,7), (⟨6, by decide⟩,6), (⟨16, by decide⟩,17), (⟨20, by decide⟩,22), (⟨15, by decide⟩,16), (⟨14, by decide⟩,15), (⟨19, by decide⟩,21), (⟨13, by decide⟩,14)]⟩,
  ⟨(147/5), [(⟨12, by decide⟩,12), (⟨18, by decide⟩,19), (⟨1, by decide⟩,1), (⟨11, by decide⟩,11), (⟨2, by decide⟩,2), (⟨10, by decide⟩,10), (⟨17, by decide⟩,18), (⟨3, by decide⟩,3), (⟨9, by decide⟩,9), (⟨4, by decide⟩,4), (⟨8, by decide⟩,8), (⟨5, by decide⟩,5), (⟨7, by decide⟩,7), (⟨6, by decide⟩,6), (⟨16, by decide⟩,17), (⟨20, by decide⟩,22), (⟨15, by decide⟩,16), (⟨14, by decide⟩,15), (⟨19, by decide⟩,21), (⟨13, by decide⟩,14)]⟩,
  ⟨(883/30), [(⟨18, by decide⟩,19), (⟨11, by decide⟩,11), (⟨1, by decide⟩,1), (⟨10, by decide⟩,10), (⟨2, by decide⟩,2), (⟨17, by decide⟩,18), (⟨9, by decide⟩,9), (⟨3, by decide⟩,3), (⟨8, by decide⟩,8), (⟨4, by decide⟩,4), (⟨7, by decide⟩,7), (⟨5, by decide⟩,5), (⟨6, by decide⟩,6), (⟨16, by decide⟩,17), (⟨20, by decide⟩,22), (⟨15, by decide⟩,16), (⟨14, by decide⟩,15), (⟨19, by decide⟩,21), (⟨13, by decide⟩,14), (⟨12, by decide⟩,13)]⟩,
  ⟨(59/2), [(⟨11, by decide⟩,11), (⟨1, by decide⟩,1), (⟨10, by decide⟩,10), (⟨2, by decide⟩,2), (⟨17, by decide⟩,18), (⟨9, by decide⟩,9), (⟨3, by decide⟩,3), (⟨8, by decide⟩,8), (⟨4, by decide⟩,4), (⟨7, by decide⟩,7), (⟨5, by decide⟩,5), (⟨6, by decide⟩,6), (⟨16, by decide⟩,17), (⟨20, by decide⟩,22), (⟨15, by decide⟩,16), (⟨14, by decide⟩,15), (⟨19, by decide⟩,21), (⟨13, by decide⟩,14), (⟨12, by decide⟩,13), (⟨18, by decide⟩,20)]⟩,
  ⟨(2073/70), [(⟨11, by decide⟩,11), (⟨1, by decide⟩,1), (⟨10, by decide⟩,10), (⟨17, by decide⟩,18), (⟨2, by decide⟩,2), (⟨9, by decide⟩,9), (⟨3, by decide⟩,3), (⟨8, by decide⟩,8), (⟨4, by decide⟩,4), (⟨7, by decide⟩,7), (⟨5, by decide⟩,5), (⟨6, by decide⟩,6), (⟨16, by decide⟩,17), (⟨20, by decide⟩,22), (⟨15, by decide⟩,16), (⟨14, by decide⟩,15), (⟨19, by decide⟩,21), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13)]⟩,
  ⟨(2373/80), [(⟨11, by decide⟩,11), (⟨1, by decide⟩,1), (⟨17, by decide⟩,18), (⟨10, by decide⟩,10), (⟨2, by decide⟩,2), (⟨9, by decide⟩,9), (⟨3, by decide⟩,3), (⟨8, by decide⟩,8), (⟨4, by decide⟩,4), (⟨7, by decide⟩,7), (⟨5, by decide⟩,5), (⟨6, by decide⟩,6), (⟨16, by decide⟩,17), (⟨20, by decide⟩,22), (⟨15, by decide⟩,16), (⟨14, by decide⟩,15), (⟨19, by decide⟩,21), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13)]⟩,
  ⟨(297/10), [(⟨11, by decide⟩,11), (⟨17, by decide⟩,18), (⟨1, by decide⟩,1), (⟨10, by decide⟩,10), (⟨2, by decide⟩,2), (⟨9, by decide⟩,9), (⟨3, by decide⟩,3), (⟨8, by decide⟩,8), (⟨4, by decide⟩,4), (⟨7, by decide⟩,7), (⟨5, by decide⟩,5), (⟨6, by decide⟩,6), (⟨16, by decide⟩,17), (⟨20, by decide⟩,22), (⟨15, by decide⟩,16), (⟨14, by decide⟩,15), (⟨19, by decide⟩,21), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13)]⟩,
  ⟨(119/4), [(⟨17, by decide⟩,18), (⟨10, by decide⟩,10), (⟨1, by decide⟩,1), (⟨9, by decide⟩,9), (⟨2, by decide⟩,2), (⟨8, by decide⟩,8), (⟨3, by decide⟩,3), (⟨7, by decide⟩,7), (⟨4, by decide⟩,4), (⟨16, by decide⟩,17), (⟨6, by decide⟩,6), (⟨5, by decide⟩,5), (⟨20, by decide⟩,22), (⟨15, by decide⟩,16), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13), (⟨11, by decide⟩,12)]⟩,
  ⟨(893/30), [(⟨17, by decide⟩,18), (⟨10, by decide⟩,10), (⟨1, by decide⟩,1), (⟨9, by decide⟩,9), (⟨2, by decide⟩,2), (⟨8, by decide⟩,8), (⟨3, by decide⟩,3), (⟨7, by decide⟩,7), (⟨16, by decide⟩,17), (⟨4, by decide⟩,4), (⟨6, by decide⟩,6), (⟨5, by decide⟩,5), (⟨20, by decide⟩,22), (⟨15, by decide⟩,16), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13), (⟨11, by decide⟩,12)]⟩
]
private theorem ramseyCells21Part77_checked :
    ramseyCellCheck 33 (3/10) (45/7) (893/30) (⟨0, by decide⟩ : Fin 21) (4971/170)
      ramseyCells21Part77 = true := by decide +kernel

private def ramseyCells21Part78 : List (RamseyCell 21) := [
  ⟨(3879/130), [(⟨17, by decide⟩,18), (⟨10, by decide⟩,10), (⟨1, by decide⟩,1), (⟨9, by decide⟩,9), (⟨2, by decide⟩,2), (⟨8, by decide⟩,8), (⟨3, by decide⟩,3), (⟨16, by decide⟩,17), (⟨7, by decide⟩,7), (⟨4, by decide⟩,4), (⟨6, by decide⟩,6), (⟨5, by decide⟩,5), (⟨20, by decide⟩,22), (⟨15, by decide⟩,16), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13), (⟨11, by decide⟩,12)]⟩,
  ⟨(5073/170), [(⟨17, by decide⟩,18), (⟨10, by decide⟩,10), (⟨1, by decide⟩,1), (⟨9, by decide⟩,9), (⟨2, by decide⟩,2), (⟨8, by decide⟩,8), (⟨16, by decide⟩,17), (⟨3, by decide⟩,3), (⟨7, by decide⟩,7), (⟨4, by decide⟩,4), (⟨6, by decide⟩,6), (⟨5, by decide⟩,5), (⟨20, by decide⟩,22), (⟨15, by decide⟩,16), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13), (⟨11, by decide⟩,12)]⟩,
  ⟨(299/10), [(⟨10, by decide⟩,10), (⟨1, by decide⟩,1), (⟨9, by decide⟩,9), (⟨2, by decide⟩,2), (⟨8, by decide⟩,8), (⟨16, by decide⟩,17), (⟨3, by decide⟩,3), (⟨7, by decide⟩,7), (⟨4, by decide⟩,4), (⟨6, by decide⟩,6), (⟨5, by decide⟩,5), (⟨20, by decide⟩,22), (⟨15, by decide⟩,16), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13), (⟨11, by decide⟩,12), (⟨17, by decide⟩,19)]⟩,
  ⟨(1047/35), [(⟨10, by decide⟩,10), (⟨1, by decide⟩,1), (⟨9, by decide⟩,9), (⟨2, by decide⟩,2), (⟨8, by decide⟩,8), (⟨16, by decide⟩,17), (⟨3, by decide⟩,3), (⟨7, by decide⟩,7), (⟨4, by decide⟩,4), (⟨6, by decide⟩,6), (⟨20, by decide⟩,22), (⟨5, by decide⟩,5), (⟨15, by decide⟩,16), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13), (⟨11, by decide⟩,12), (⟨17, by decide⟩,19)]⟩,
  ⟨(1197/40), [(⟨10, by decide⟩,10), (⟨1, by decide⟩,1), (⟨9, by decide⟩,9), (⟨2, by decide⟩,2), (⟨8, by decide⟩,8), (⟨16, by decide⟩,17), (⟨3, by decide⟩,3), (⟨7, by decide⟩,7), (⟨4, by decide⟩,4), (⟨20, by decide⟩,22), (⟨6, by decide⟩,6), (⟨5, by decide⟩,5), (⟨15, by decide⟩,16), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13), (⟨11, by decide⟩,12), (⟨17, by decide⟩,19)]⟩,
  ⟨(2097/70), [(⟨10, by decide⟩,10), (⟨1, by decide⟩,1), (⟨9, by decide⟩,9), (⟨2, by decide⟩,2), (⟨16, by decide⟩,17), (⟨8, by decide⟩,8), (⟨3, by decide⟩,3), (⟨7, by decide⟩,7), (⟨20, by decide⟩,22), (⟨4, by decide⟩,4), (⟨6, by decide⟩,6), (⟨5, by decide⟩,5), (⟨15, by decide⟩,16), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13), (⟨11, by decide⟩,12), (⟨17, by decide⟩,19)]⟩,
  ⟨(3897/130), [(⟨10, by decide⟩,10), (⟨1, by decide⟩,1), (⟨9, by decide⟩,9), (⟨16, by decide⟩,17), (⟨2, by decide⟩,2), (⟨8, by decide⟩,8), (⟨3, by decide⟩,3), (⟨7, by decide⟩,7), (⟨20, by decide⟩,22), (⟨4, by decide⟩,4), (⟨6, by decide⟩,6), (⟨5, by decide⟩,5), (⟨15, by decide⟩,16), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13), (⟨11, by decide⟩,12), (⟨17, by decide⟩,19)]⟩,
  ⟨(5097/170), [(⟨10, by decide⟩,10), (⟨1, by decide⟩,1), (⟨9, by decide⟩,9), (⟨16, by decide⟩,17), (⟨2, by decide⟩,2), (⟨8, by decide⟩,8), (⟨3, by decide⟩,3), (⟨20, by decide⟩,22), (⟨7, by decide⟩,7), (⟨4, by decide⟩,4), (⟨6, by decide⟩,6), (⟨5, by decide⟩,5), (⟨15, by decide⟩,16), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13), (⟨11, by decide⟩,12), (⟨17, by decide⟩,19)]⟩,
  ⟨30, [(⟨10, by decide⟩,10), (⟨1, by decide⟩,1), (⟨9, by decide⟩,9), (⟨16, by decide⟩,17), (⟨2, by decide⟩,2), (⟨8, by decide⟩,8), (⟨20, by decide⟩,22), (⟨3, by decide⟩,3), (⟨7, by decide⟩,7), (⟨4, by decide⟩,4), (⟨6, by decide⟩,6), (⟨5, by decide⟩,5), (⟨15, by decide⟩,16), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13), (⟨11, by decide⟩,12), (⟨17, by decide⟩,19)]⟩,
  ⟨(451/15), [(⟨9, by decide⟩,9), (⟨1, by decide⟩,1), (⟨16, by decide⟩,17), (⟨8, by decide⟩,8), (⟨2, by decide⟩,2), (⟨20, by decide⟩,22), (⟨7, by decide⟩,7), (⟨3, by decide⟩,3), (⟨6, by decide⟩,6), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5), (⟨15, by decide⟩,16), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13), (⟨11, by decide⟩,12), (⟨17, by decide⟩,19), (⟨10, by decide⟩,11)]⟩
]
private theorem ramseyCells21Part78_checked :
    ramseyCellCheck 33 (3/10) (45/7) (451/15) (⟨0, by decide⟩ : Fin 21) (893/30)
      ramseyCells21Part78 = true := by decide +kernel

private def ramseyCells21Part79 : List (RamseyCell 21) := [
  ⟨(301/10), [(⟨9, by decide⟩,9), (⟨1, by decide⟩,1), (⟨16, by decide⟩,17), (⟨8, by decide⟩,8), (⟨20, by decide⟩,22), (⟨2, by decide⟩,2), (⟨7, by decide⟩,7), (⟨3, by decide⟩,3), (⟨6, by decide⟩,6), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5), (⟨15, by decide⟩,16), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13), (⟨11, by decide⟩,12), (⟨17, by decide⟩,19), (⟨10, by decide⟩,11)]⟩,
  ⟨(5733/190), [(⟨9, by decide⟩,9), (⟨16, by decide⟩,17), (⟨1, by decide⟩,1), (⟨20, by decide⟩,22), (⟨8, by decide⟩,8), (⟨2, by decide⟩,2), (⟨7, by decide⟩,7), (⟨3, by decide⟩,3), (⟨6, by decide⟩,6), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5), (⟨15, by decide⟩,16), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨10, by decide⟩,11)]⟩,
  ⟨(423/14), [(⟨9, by decide⟩,9), (⟨16, by decide⟩,17), (⟨20, by decide⟩,22), (⟨1, by decide⟩,1), (⟨8, by decide⟩,8), (⟨2, by decide⟩,2), (⟨7, by decide⟩,7), (⟨3, by decide⟩,3), (⟨6, by decide⟩,6), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5), (⟨15, by decide⟩,16), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨10, by decide⟩,11)]⟩,
  ⟨(2421/80), [(⟨16, by decide⟩,17), (⟨9, by decide⟩,9), (⟨20, by decide⟩,22), (⟨1, by decide⟩,1), (⟨8, by decide⟩,8), (⟨2, by decide⟩,2), (⟨7, by decide⟩,7), (⟨3, by decide⟩,3), (⟨6, by decide⟩,6), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5), (⟨15, by decide⟩,16), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨10, by decide⟩,11)]⟩,
  ⟨(303/10), [(⟨9, by decide⟩,9), (⟨20, by decide⟩,22), (⟨1, by decide⟩,1), (⟨8, by decide⟩,8), (⟨2, by decide⟩,2), (⟨7, by decide⟩,7), (⟨3, by decide⟩,3), (⟨6, by decide⟩,6), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5), (⟨15, by decide⟩,16), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨10, by decide⟩,11), (⟨16, by decide⟩,18)]⟩,
  ⟨(607/20), [(⟨8, by decide⟩,8), (⟨1, by decide⟩,1), (⟨7, by decide⟩,7), (⟨2, by decide⟩,2), (⟨6, by decide⟩,6), (⟨3, by decide⟩,3), (⟨15, by decide⟩,16), (⟨5, by decide⟩,5), (⟨4, by decide⟩,4), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨10, by decide⟩,11), (⟨16, by decide⟩,18), (⟨20, by decide⟩,23), (⟨9, by decide⟩,10)]⟩,
  ⟨(911/30), [(⟨8, by decide⟩,8), (⟨1, by decide⟩,1), (⟨7, by decide⟩,7), (⟨2, by decide⟩,2), (⟨6, by decide⟩,6), (⟨15, by decide⟩,16), (⟨3, by decide⟩,3), (⟨5, by decide⟩,5), (⟨4, by decide⟩,4), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨10, by decide⟩,11), (⟨16, by decide⟩,18), (⟨20, by decide⟩,23), (⟨9, by decide⟩,10)]⟩,
  ⟨(3957/130), [(⟨8, by decide⟩,8), (⟨1, by decide⟩,1), (⟨7, by decide⟩,7), (⟨2, by decide⟩,2), (⟨15, by decide⟩,16), (⟨6, by decide⟩,6), (⟨3, by decide⟩,3), (⟨5, by decide⟩,5), (⟨4, by decide⟩,4), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨10, by decide⟩,11), (⟨16, by decide⟩,18), (⟨20, by decide⟩,23), (⟨9, by decide⟩,10)]⟩,
  ⟨(609/20), [(⟨8, by decide⟩,8), (⟨1, by decide⟩,1), (⟨7, by decide⟩,7), (⟨15, by decide⟩,16), (⟨2, by decide⟩,2), (⟨6, by decide⟩,6), (⟨3, by decide⟩,3), (⟨5, by decide⟩,5), (⟨4, by decide⟩,4), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨10, by decide⟩,11), (⟨16, by decide⟩,18), (⟨20, by decide⟩,23), (⟨9, by decide⟩,10)]⟩,
  ⟨(61/2), [(⟨8, by decide⟩,8), (⟨1, by decide⟩,1), (⟨7, by decide⟩,7), (⟨15, by decide⟩,16), (⟨2, by decide⟩,2), (⟨6, by decide⟩,6), (⟨3, by decide⟩,3), (⟨5, by decide⟩,5), (⟨4, by decide⟩,4), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨10, by decide⟩,11), (⟨20, by decide⟩,23), (⟨16, by decide⟩,18), (⟨9, by decide⟩,10)]⟩
]
private theorem ramseyCells21Part79_checked :
    ramseyCellCheck 33 (3/10) (45/7) (61/2) (⟨0, by decide⟩ : Fin 21) (451/15)
      ramseyCells21Part79 = true := by decide +kernel

private def ramseyCells21Part80 : List (RamseyCell 21) := [
  ⟨(1068/35), [(⟨8, by decide⟩,8), (⟨1, by decide⟩,1), (⟨7, by decide⟩,7), (⟨15, by decide⟩,16), (⟨2, by decide⟩,2), (⟨6, by decide⟩,6), (⟨3, by decide⟩,3), (⟨5, by decide⟩,5), (⟨19, by decide⟩,21), (⟨4, by decide⟩,4), (⟨14, by decide⟩,15), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨10, by decide⟩,11), (⟨20, by decide⟩,23), (⟨16, by decide⟩,18), (⟨9, by decide⟩,10)]⟩,
  ⟨(1221/40), [(⟨8, by decide⟩,8), (⟨1, by decide⟩,1), (⟨7, by decide⟩,7), (⟨15, by decide⟩,16), (⟨2, by decide⟩,2), (⟨6, by decide⟩,6), (⟨3, by decide⟩,3), (⟨19, by decide⟩,21), (⟨5, by decide⟩,5), (⟨4, by decide⟩,4), (⟨14, by decide⟩,15), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨10, by decide⟩,11), (⟨20, by decide⟩,23), (⟨16, by decide⟩,18), (⟨9, by decide⟩,10)]⟩,
  ⟨(2139/70), [(⟨8, by decide⟩,8), (⟨1, by decide⟩,1), (⟨15, by decide⟩,16), (⟨7, by decide⟩,7), (⟨2, by decide⟩,2), (⟨6, by decide⟩,6), (⟨19, by decide⟩,21), (⟨3, by decide⟩,3), (⟨5, by decide⟩,5), (⟨4, by decide⟩,4), (⟨14, by decide⟩,15), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨10, by decide⟩,11), (⟨20, by decide⟩,23), (⟨16, by decide⟩,18), (⟨9, by decide⟩,10)]⟩,
  ⟨(795/26), [(⟨8, by decide⟩,8), (⟨15, by decide⟩,16), (⟨1, by decide⟩,1), (⟨7, by decide⟩,7), (⟨2, by decide⟩,2), (⟨6, by decide⟩,6), (⟨19, by decide⟩,21), (⟨3, by decide⟩,3), (⟨5, by decide⟩,5), (⟨4, by decide⟩,4), (⟨14, by decide⟩,15), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨10, by decide⟩,11), (⟨20, by decide⟩,23), (⟨16, by decide⟩,18), (⟨9, by decide⟩,10)]⟩,
  ⟨(5199/170), [(⟨8, by decide⟩,8), (⟨15, by decide⟩,16), (⟨1, by decide⟩,1), (⟨7, by decide⟩,7), (⟨2, by decide⟩,2), (⟨19, by decide⟩,21), (⟨6, by decide⟩,6), (⟨3, by decide⟩,3), (⟨5, by decide⟩,5), (⟨4, by decide⟩,4), (⟨14, by decide⟩,15), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨10, by decide⟩,11), (⟨20, by decide⟩,23), (⟨16, by decide⟩,18), (⟨9, by decide⟩,10)]⟩,
  ⟨(153/5), [(⟨8, by decide⟩,8), (⟨15, by decide⟩,16), (⟨1, by decide⟩,1), (⟨7, by decide⟩,7), (⟨19, by decide⟩,21), (⟨2, by decide⟩,2), (⟨6, by decide⟩,6), (⟨3, by decide⟩,3), (⟨5, by decide⟩,5), (⟨4, by decide⟩,4), (⟨14, by decide⟩,15), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨10, by decide⟩,11), (⟨20, by decide⟩,23), (⟨16, by decide⟩,18), (⟨9, by decide⟩,10)]⟩,
  ⟨(92/3), [(⟨15, by decide⟩,16), (⟨7, by decide⟩,7), (⟨1, by decide⟩,1), (⟨19, by decide⟩,21), (⟨6, by decide⟩,6), (⟨2, by decide⟩,2), (⟨5, by decide⟩,5), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨14, by decide⟩,15), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨20, by decide⟩,23), (⟨10, by decide⟩,11), (⟨16, by decide⟩,18), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9)]⟩,
  ⟨(307/10), [(⟨15, by decide⟩,16), (⟨7, by decide⟩,7), (⟨19, by decide⟩,21), (⟨1, by decide⟩,1), (⟨6, by decide⟩,6), (⟨2, by decide⟩,2), (⟨5, by decide⟩,5), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨14, by decide⟩,15), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨20, by decide⟩,23), (⟨10, by decide⟩,11), (⟨16, by decide⟩,18), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9)]⟩,
  ⟨(5847/190), [(⟨19, by decide⟩,21), (⟨7, by decide⟩,7), (⟨1, by decide⟩,1), (⟨6, by decide⟩,6), (⟨2, by decide⟩,2), (⟨5, by decide⟩,5), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨14, by decide⟩,15), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨20, by decide⟩,23), (⟨16, by decide⟩,18), (⟨10, by decide⟩,11), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9), (⟨15, by decide⟩,17)]⟩,
  ⟨(2157/70), [(⟨7, by decide⟩,7), (⟨1, by decide⟩,1), (⟨6, by decide⟩,6), (⟨2, by decide⟩,2), (⟨5, by decide⟩,5), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨14, by decide⟩,15), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨20, by decide⟩,23), (⟨16, by decide⟩,18), (⟨10, by decide⟩,11), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9), (⟨15, by decide⟩,17), (⟨19, by decide⟩,22)]⟩
]
private theorem ramseyCells21Part80_checked :
    ramseyCellCheck 33 (3/10) (45/7) (2157/70) (⟨0, by decide⟩ : Fin 21) (61/2)
      ramseyCells21Part80 = true := by decide +kernel

private def ramseyCells21Part81 : List (RamseyCell 21) := [
  ⟨(309/10), [(⟨7, by decide⟩,7), (⟨1, by decide⟩,1), (⟨6, by decide⟩,6), (⟨2, by decide⟩,2), (⟨5, by decide⟩,5), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨14, by decide⟩,15), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨20, by decide⟩,23), (⟨16, by decide⟩,18), (⟨10, by decide⟩,11), (⟨9, by decide⟩,10), (⟨15, by decide⟩,17), (⟨8, by decide⟩,9), (⟨19, by decide⟩,22)]⟩,
  ⟨(619/20), [(⟨6, by decide⟩,6), (⟨1, by decide⟩,1), (⟨5, by decide⟩,5), (⟨2, by decide⟩,2), (⟨14, by decide⟩,15), (⟨4, by decide⟩,4), (⟨3, by decide⟩,3), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨11, by decide⟩,12), (⟨20, by decide⟩,23), (⟨16, by decide⟩,18), (⟨10, by decide⟩,11), (⟨9, by decide⟩,10), (⟨15, by decide⟩,17), (⟨19, by decide⟩,22), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8)]⟩,
  ⟨(929/30), [(⟨6, by decide⟩,6), (⟨1, by decide⟩,1), (⟨5, by decide⟩,5), (⟨14, by decide⟩,15), (⟨2, by decide⟩,2), (⟨4, by decide⟩,4), (⟨3, by decide⟩,3), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨11, by decide⟩,12), (⟨20, by decide⟩,23), (⟨16, by decide⟩,18), (⟨10, by decide⟩,11), (⟨9, by decide⟩,10), (⟨15, by decide⟩,17), (⟨19, by decide⟩,22), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8)]⟩,
  ⟨(931/30), [(⟨6, by decide⟩,6), (⟨1, by decide⟩,1), (⟨14, by decide⟩,15), (⟨5, by decide⟩,5), (⟨2, by decide⟩,2), (⟨4, by decide⟩,4), (⟨3, by decide⟩,3), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨11, by decide⟩,12), (⟨20, by decide⟩,23), (⟨16, by decide⟩,18), (⟨10, by decide⟩,11), (⟨9, by decide⟩,10), (⟨15, by decide⟩,17), (⟨19, by decide⟩,22), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8)]⟩,
  ⟨(807/26), [(⟨6, by decide⟩,6), (⟨1, by decide⟩,1), (⟨14, by decide⟩,15), (⟨5, by decide⟩,5), (⟨2, by decide⟩,2), (⟨4, by decide⟩,4), (⟨3, by decide⟩,3), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨20, by decide⟩,23), (⟨11, by decide⟩,12), (⟨16, by decide⟩,18), (⟨10, by decide⟩,11), (⟨9, by decide⟩,10), (⟨15, by decide⟩,17), (⟨19, by decide⟩,22), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8)]⟩,
  ⟨(621/20), [(⟨6, by decide⟩,6), (⟨14, by decide⟩,15), (⟨1, by decide⟩,1), (⟨5, by decide⟩,5), (⟨2, by decide⟩,2), (⟨4, by decide⟩,4), (⟨3, by decide⟩,3), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨20, by decide⟩,23), (⟨11, by decide⟩,12), (⟨16, by decide⟩,18), (⟨10, by decide⟩,11), (⟨9, by decide⟩,10), (⟨15, by decide⟩,17), (⟨19, by decide⟩,22), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8)]⟩,
  ⟨(311/10), [(⟨6, by decide⟩,6), (⟨14, by decide⟩,15), (⟨1, by decide⟩,1), (⟨5, by decide⟩,5), (⟨2, by decide⟩,2), (⟨4, by decide⟩,4), (⟨3, by decide⟩,3), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨20, by decide⟩,23), (⟨11, by decide⟩,12), (⟨16, by decide⟩,18), (⟨10, by decide⟩,11), (⟨9, by decide⟩,10), (⟨19, by decide⟩,22), (⟨15, by decide⟩,17), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8)]⟩,
  ⟨(1089/35), [(⟨6, by decide⟩,6), (⟨14, by decide⟩,15), (⟨1, by decide⟩,1), (⟨5, by decide⟩,5), (⟨2, by decide⟩,2), (⟨4, by decide⟩,4), (⟨18, by decide⟩,20), (⟨3, by decide⟩,3), (⟨13, by decide⟩,14), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨20, by decide⟩,23), (⟨11, by decide⟩,12), (⟨16, by decide⟩,18), (⟨10, by decide⟩,11), (⟨9, by decide⟩,10), (⟨19, by decide⟩,22), (⟨15, by decide⟩,17), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8)]⟩,
  ⟨(249/8), [(⟨6, by decide⟩,6), (⟨14, by decide⟩,15), (⟨1, by decide⟩,1), (⟨5, by decide⟩,5), (⟨2, by decide⟩,2), (⟨18, by decide⟩,20), (⟨4, by decide⟩,4), (⟨3, by decide⟩,3), (⟨13, by decide⟩,14), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨20, by decide⟩,23), (⟨11, by decide⟩,12), (⟨16, by decide⟩,18), (⟨10, by decide⟩,11), (⟨9, by decide⟩,10), (⟨19, by decide⟩,22), (⟨15, by decide⟩,17), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8)]⟩,
  ⟨(2181/70), [(⟨14, by decide⟩,15), (⟨6, by decide⟩,6), (⟨1, by decide⟩,1), (⟨5, by decide⟩,5), (⟨18, by decide⟩,20), (⟨2, by decide⟩,2), (⟨4, by decide⟩,4), (⟨3, by decide⟩,3), (⟨13, by decide⟩,14), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨20, by decide⟩,23), (⟨11, by decide⟩,12), (⟨16, by decide⟩,18), (⟨10, by decide⟩,11), (⟨9, by decide⟩,10), (⟨19, by decide⟩,22), (⟨15, by decide⟩,17), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8)]⟩
]
private theorem ramseyCells21Part81_checked :
    ramseyCellCheck 33 (3/10) (45/7) (2181/70) (⟨0, by decide⟩ : Fin 21) (2157/70)
      ramseyCells21Part81 = true := by decide +kernel

private def ramseyCells21Part82 : List (RamseyCell 21) := [
  ⟨(4053/130), [(⟨6, by decide⟩,6), (⟨1, by decide⟩,1), (⟨5, by decide⟩,5), (⟨18, by decide⟩,20), (⟨2, by decide⟩,2), (⟨4, by decide⟩,4), (⟨3, by decide⟩,3), (⟨13, by decide⟩,14), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨20, by decide⟩,23), (⟨11, by decide⟩,12), (⟨16, by decide⟩,18), (⟨10, by decide⟩,11), (⟨9, by decide⟩,10), (⟨19, by decide⟩,22), (⟨15, by decide⟩,17), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨14, by decide⟩,16)]⟩,
  ⟨(5301/170), [(⟨6, by decide⟩,6), (⟨1, by decide⟩,1), (⟨18, by decide⟩,20), (⟨5, by decide⟩,5), (⟨2, by decide⟩,2), (⟨4, by decide⟩,4), (⟨3, by decide⟩,3), (⟨13, by decide⟩,14), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨20, by decide⟩,23), (⟨11, by decide⟩,12), (⟨16, by decide⟩,18), (⟨10, by decide⟩,11), (⟨9, by decide⟩,10), (⟨19, by decide⟩,22), (⟨15, by decide⟩,17), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨14, by decide⟩,16)]⟩,
  ⟨(156/5), [(⟨6, by decide⟩,6), (⟨18, by decide⟩,20), (⟨1, by decide⟩,1), (⟨5, by decide⟩,5), (⟨2, by decide⟩,2), (⟨4, by decide⟩,4), (⟨3, by decide⟩,3), (⟨13, by decide⟩,14), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨20, by decide⟩,23), (⟨11, by decide⟩,12), (⟨16, by decide⟩,18), (⟨10, by decide⟩,11), (⟨9, by decide⟩,10), (⟨19, by decide⟩,22), (⟨15, by decide⟩,17), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨14, by decide⟩,16)]⟩,
  ⟨(469/15), [(⟨18, by decide⟩,20), (⟨5, by decide⟩,5), (⟨1, by decide⟩,1), (⟨4, by decide⟩,4), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨13, by decide⟩,14), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨20, by decide⟩,23), (⟨11, by decide⟩,12), (⟨16, by decide⟩,18), (⟨10, by decide⟩,11), (⟨19, by decide⟩,22), (⟨9, by decide⟩,10), (⟨15, by decide⟩,17), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨14, by decide⟩,16), (⟨6, by decide⟩,7)]⟩,
  ⟨(313/10), [(⟨5, by decide⟩,5), (⟨1, by decide⟩,1), (⟨4, by decide⟩,4), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨13, by decide⟩,14), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨20, by decide⟩,23), (⟨11, by decide⟩,12), (⟨16, by decide⟩,18), (⟨10, by decide⟩,11), (⟨19, by decide⟩,22), (⟨9, by decide⟩,10), (⟨15, by decide⟩,17), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨14, by decide⟩,16), (⟨6, by decide⟩,7), (⟨18, by decide⟩,21)]⟩,
  ⟨(2199/70), [(⟨5, by decide⟩,5), (⟨1, by decide⟩,1), (⟨4, by decide⟩,4), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨13, by decide⟩,14), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨20, by decide⟩,23), (⟨11, by decide⟩,12), (⟨16, by decide⟩,18), (⟨10, by decide⟩,11), (⟨19, by decide⟩,22), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨14, by decide⟩,16), (⟨18, by decide⟩,21), (⟨6, by decide⟩,7)]⟩,
  ⟨(63/2), [(⟨5, by decide⟩,5), (⟨1, by decide⟩,1), (⟨4, by decide⟩,4), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨13, by decide⟩,14), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨20, by decide⟩,23), (⟨11, by decide⟩,12), (⟨16, by decide⟩,18), (⟨10, by decide⟩,11), (⟨19, by decide⟩,22), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9), (⟨14, by decide⟩,16), (⟨7, by decide⟩,8), (⟨18, by decide⟩,21), (⟨6, by decide⟩,7)]⟩,
  ⟨(631/20), [(⟨4, by decide⟩,4), (⟨1, by decide⟩,1), (⟨13, by decide⟩,14), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨20, by decide⟩,23), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨10, by decide⟩,11), (⟨19, by decide⟩,22), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9), (⟨14, by decide⟩,16), (⟨18, by decide⟩,21), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6)]⟩,
  ⟨(947/30), [(⟨4, by decide⟩,4), (⟨13, by decide⟩,14), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨20, by decide⟩,23), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨10, by decide⟩,11), (⟨19, by decide⟩,22), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9), (⟨14, by decide⟩,16), (⟨18, by decide⟩,21), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6)]⟩,
  ⟨(949/30), [(⟨13, by decide⟩,14), (⟨4, by decide⟩,4), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨20, by decide⟩,23), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨10, by decide⟩,11), (⟨19, by decide⟩,22), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9), (⟨14, by decide⟩,16), (⟨18, by decide⟩,21), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6)]⟩
]
private theorem ramseyCells21Part82_checked :
    ramseyCellCheck 33 (3/10) (45/7) (949/30) (⟨0, by decide⟩ : Fin 21) (2181/70)
      ramseyCells21Part82 = true := by decide +kernel

private def ramseyCells21Part83 : List (RamseyCell 21) := [
  ⟨(4113/130), [(⟨13, by decide⟩,14), (⟨4, by decide⟩,4), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨20, by decide⟩,23), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨10, by decide⟩,11), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9), (⟨14, by decide⟩,16), (⟨18, by decide⟩,21), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6)]⟩,
  ⟨(633/20), [(⟨4, by decide⟩,4), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨20, by decide⟩,23), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨10, by decide⟩,11), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9), (⟨14, by decide⟩,16), (⟨18, by decide⟩,21), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6), (⟨13, by decide⟩,15)]⟩,
  ⟨(317/10), [(⟨4, by decide⟩,4), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨17, by decide⟩,19), (⟨20, by decide⟩,23), (⟨12, by decide⟩,13), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨10, by decide⟩,11), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9), (⟨18, by decide⟩,21), (⟨14, by decide⟩,16), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6), (⟨13, by decide⟩,15)]⟩,
  ⟨(222/7), [(⟨4, by decide⟩,4), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨17, by decide⟩,19), (⟨2, by decide⟩,2), (⟨20, by decide⟩,23), (⟨12, by decide⟩,13), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨10, by decide⟩,11), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9), (⟨18, by decide⟩,21), (⟨14, by decide⟩,16), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6), (⟨13, by decide⟩,15)]⟩,
  ⟨(1269/40), [(⟨4, by decide⟩,4), (⟨1, by decide⟩,1), (⟨17, by decide⟩,19), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨20, by decide⟩,23), (⟨12, by decide⟩,13), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨10, by decide⟩,11), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9), (⟨18, by decide⟩,21), (⟨14, by decide⟩,16), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6), (⟨13, by decide⟩,15)]⟩,
  ⟨(4131/130), [(⟨4, by decide⟩,4), (⟨17, by decide⟩,19), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨20, by decide⟩,23), (⟨12, by decide⟩,13), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨10, by decide⟩,11), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9), (⟨18, by decide⟩,21), (⟨14, by decide⟩,16), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨13, by decide⟩,15), (⟨5, by decide⟩,6)]⟩,
  ⟨(5403/170), [(⟨17, by decide⟩,19), (⟨4, by decide⟩,4), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨20, by decide⟩,23), (⟨12, by decide⟩,13), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨10, by decide⟩,11), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9), (⟨18, by decide⟩,21), (⟨14, by decide⟩,16), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨13, by decide⟩,15), (⟨5, by decide⟩,6)]⟩,
  ⟨(159/5), [(⟨4, by decide⟩,4), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨20, by decide⟩,23), (⟨12, by decide⟩,13), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨10, by decide⟩,11), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9), (⟨18, by decide⟩,21), (⟨14, by decide⟩,16), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨13, by decide⟩,15), (⟨5, by decide⟩,6), (⟨17, by decide⟩,20)]⟩,
  ⟨(319/10), [(⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨20, by decide⟩,23), (⟨12, by decide⟩,13), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨10, by decide⟩,11), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨18, by decide⟩,21), (⟨8, by decide⟩,9), (⟨14, by decide⟩,16), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨13, by decide⟩,15), (⟨5, by decide⟩,6), (⟨17, by decide⟩,20), (⟨4, by decide⟩,5)]⟩,
  ⟨(6063/190), [(⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨20, by decide⟩,23), (⟨2, by decide⟩,2), (⟨12, by decide⟩,13), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨10, by decide⟩,11), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨18, by decide⟩,21), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨13, by decide⟩,15), (⟨17, by decide⟩,20), (⟨5, by decide⟩,6), (⟨4, by decide⟩,5)]⟩
]
private theorem ramseyCells21Part83_checked :
    ramseyCellCheck 33 (3/10) (45/7) (6063/190) (⟨0, by decide⟩ : Fin 21) (949/30)
      ramseyCells21Part83 = true := by decide +kernel

private def ramseyCells21Part84 : List (RamseyCell 21) := [
  ⟨(5427/170), [(⟨3, by decide⟩,3), (⟨20, by decide⟩,23), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨12, by decide⟩,13), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨10, by decide⟩,11), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨18, by decide⟩,21), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨13, by decide⟩,15), (⟨17, by decide⟩,20), (⟨5, by decide⟩,6), (⟨4, by decide⟩,5)]⟩,
  ⟨(639/20), [(⟨20, by decide⟩,23), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨12, by decide⟩,13), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨10, by decide⟩,11), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨18, by decide⟩,21), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨13, by decide⟩,15), (⟨17, by decide⟩,20), (⟨5, by decide⟩,6), (⟨4, by decide⟩,5)]⟩,
  ⟨(2559/80), [(⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨12, by decide⟩,13), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨10, by decide⟩,11), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨18, by decide⟩,21), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨13, by decide⟩,15), (⟨17, by decide⟩,20), (⟨5, by decide⟩,6), (⟨4, by decide⟩,5), (⟨20, by decide⟩,24)]⟩,
  ⟨(2241/70), [(⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨12, by decide⟩,13), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨10, by decide⟩,11), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨18, by decide⟩,21), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨13, by decide⟩,15), (⟨17, by decide⟩,20), (⟨5, by decide⟩,6), (⟨20, by decide⟩,24), (⟨4, by decide⟩,5)]⟩,
  ⟨(321/10), [(⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨12, by decide⟩,13), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨10, by decide⟩,11), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨18, by decide⟩,21), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨13, by decide⟩,15), (⟨6, by decide⟩,7), (⟨17, by decide⟩,20), (⟨5, by decide⟩,6), (⟨20, by decide⟩,24), (⟨4, by decide⟩,5)]⟩,
  ⟨(643/20), [(⟨12, by decide⟩,13), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨9, by decide⟩,10), (⟨18, by decide⟩,21), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨13, by decide⟩,15), (⟨17, by decide⟩,20), (⟨6, by decide⟩,7), (⟨20, by decide⟩,24), (⟨5, by decide⟩,6), (⟨4, by decide⟩,5), (⟨3, by decide⟩,4)]⟩,
  ⟨(193/6), [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨9, by decide⟩,10), (⟨18, by decide⟩,21), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨13, by decide⟩,15), (⟨17, by decide⟩,20), (⟨6, by decide⟩,7), (⟨20, by decide⟩,24), (⟨5, by decide⟩,6), (⟨4, by decide⟩,5), (⟨3, by decide⟩,4), (⟨12, by decide⟩,14)]⟩,
  ⟨(967/30), [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨9, by decide⟩,10), (⟨18, by decide⟩,21), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨13, by decide⟩,15), (⟨17, by decide⟩,20), (⟨6, by decide⟩,7), (⟨20, by decide⟩,24), (⟨5, by decide⟩,6), (⟨4, by decide⟩,5), (⟨12, by decide⟩,14), (⟨3, by decide⟩,4)]⟩,
  ⟨(129/4), [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨18, by decide⟩,21), (⟨9, by decide⟩,10), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨13, by decide⟩,15), (⟨17, by decide⟩,20), (⟨6, by decide⟩,7), (⟨20, by decide⟩,24), (⟨5, by decide⟩,6), (⟨4, by decide⟩,5), (⟨12, by decide⟩,14), (⟨3, by decide⟩,4)]⟩,
  ⟨(2259/70), [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,18), (⟨19, by decide⟩,22), (⟨11, by decide⟩,12), (⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨18, by decide⟩,21), (⟨9, by decide⟩,10), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨17, by decide⟩,20), (⟨13, by decide⟩,15), (⟨6, by decide⟩,7), (⟨20, by decide⟩,24), (⟨5, by decide⟩,6), (⟨4, by decide⟩,5), (⟨12, by decide⟩,14), (⟨3, by decide⟩,4)]⟩
]
private theorem ramseyCells21Part84_checked :
    ramseyCellCheck 33 (3/10) (45/7) (2259/70) (⟨0, by decide⟩ : Fin 21) (6063/190)
      ramseyCells21Part84 = true := by decide +kernel

private def ramseyCells21Part85 : List (RamseyCell 21) := [
  ⟨(323/10), [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,18), (⟨19, by decide⟩,22), (⟨11, by decide⟩,12), (⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨18, by decide⟩,21), (⟨9, by decide⟩,10), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨17, by decide⟩,20), (⟨13, by decide⟩,15), (⟨20, by decide⟩,24), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6), (⟨4, by decide⟩,5), (⟨12, by decide⟩,14), (⟨3, by decide⟩,4)]⟩,
  ⟨(1131/35), [(⟨2, by decide⟩,2), (⟨16, by decide⟩,18), (⟨1, by decide⟩,1), (⟨19, by decide⟩,22), (⟨11, by decide⟩,12), (⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨18, by decide⟩,21), (⟨9, by decide⟩,10), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨17, by decide⟩,20), (⟨13, by decide⟩,15), (⟨20, by decide⟩,24), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6), (⟨4, by decide⟩,5), (⟨12, by decide⟩,14), (⟨3, by decide⟩,4)]⟩,
  ⟨(1293/40), [(⟨16, by decide⟩,18), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨19, by decide⟩,22), (⟨11, by decide⟩,12), (⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨18, by decide⟩,21), (⟨9, by decide⟩,10), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨17, by decide⟩,20), (⟨13, by decide⟩,15), (⟨20, by decide⟩,24), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6), (⟨4, by decide⟩,5), (⟨12, by decide⟩,14), (⟨3, by decide⟩,4)]⟩,
  ⟨(4209/130), [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨19, by decide⟩,22), (⟨11, by decide⟩,12), (⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨18, by decide⟩,21), (⟨9, by decide⟩,10), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨17, by decide⟩,20), (⟨13, by decide⟩,15), (⟨20, by decide⟩,24), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6), (⟨12, by decide⟩,14), (⟨4, by decide⟩,5), (⟨3, by decide⟩,4), (⟨16, by decide⟩,19)]⟩,
  ⟨(162/5), [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨19, by decide⟩,22), (⟨11, by decide⟩,12), (⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨18, by decide⟩,21), (⟨9, by decide⟩,10), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨17, by decide⟩,20), (⟨13, by decide⟩,15), (⟨20, by decide⟩,24), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6), (⟨12, by decide⟩,14), (⟨4, by decide⟩,5), (⟨16, by decide⟩,19), (⟨3, by decide⟩,4)]⟩,
  ⟨(65/2), [(⟨1, by decide⟩,1), (⟨19, by decide⟩,22), (⟨11, by decide⟩,12), (⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨18, by decide⟩,21), (⟨9, by decide⟩,10), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨17, by decide⟩,20), (⟨7, by decide⟩,8), (⟨13, by decide⟩,15), (⟨20, by decide⟩,24), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6), (⟨12, by decide⟩,14), (⟨4, by decide⟩,5), (⟨16, by decide⟩,19), (⟨3, by decide⟩,4), (⟨2, by decide⟩,3)]⟩,
  ⟨(6177/190), [(⟨19, by decide⟩,22), (⟨1, by decide⟩,1), (⟨11, by decide⟩,12), (⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨18, by decide⟩,21), (⟨9, by decide⟩,10), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨17, by decide⟩,20), (⟨13, by decide⟩,15), (⟨7, by decide⟩,8), (⟨20, by decide⟩,24), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6), (⟨12, by decide⟩,14), (⟨16, by decide⟩,19), (⟨4, by decide⟩,5), (⟨3, by decide⟩,4), (⟨2, by decide⟩,3)]⟩,
  ⟨(4227/130), [(⟨1, by decide⟩,1), (⟨11, by decide⟩,12), (⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨18, by decide⟩,21), (⟨9, by decide⟩,10), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨17, by decide⟩,20), (⟨13, by decide⟩,15), (⟨7, by decide⟩,8), (⟨20, by decide⟩,24), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6), (⟨12, by decide⟩,14), (⟨16, by decide⟩,19), (⟨4, by decide⟩,5), (⟨3, by decide⟩,4), (⟨2, by decide⟩,3), (⟨19, by decide⟩,23)]⟩,
  ⟨(5529/170), [(⟨1, by decide⟩,1), (⟨11, by decide⟩,12), (⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨18, by decide⟩,21), (⟨9, by decide⟩,10), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨17, by decide⟩,20), (⟨13, by decide⟩,15), (⟨20, by decide⟩,24), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6), (⟨12, by decide⟩,14), (⟨16, by decide⟩,19), (⟨4, by decide⟩,5), (⟨3, by decide⟩,4), (⟨2, by decide⟩,3), (⟨19, by decide⟩,23)]⟩,
  ⟨(2277/70), [(⟨1, by decide⟩,1), (⟨11, by decide⟩,12), (⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨18, by decide⟩,21), (⟨9, by decide⟩,10), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨17, by decide⟩,20), (⟨13, by decide⟩,15), (⟨20, by decide⟩,24), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6), (⟨12, by decide⟩,14), (⟨16, by decide⟩,19), (⟨4, by decide⟩,5), (⟨3, by decide⟩,4), (⟨19, by decide⟩,23), (⟨2, by decide⟩,3)]⟩
]
private theorem ramseyCells21Part85_checked :
    ramseyCellCheck 33 (3/10) (45/7) (2277/70) (⟨0, by decide⟩ : Fin 21) (2259/70)
      ramseyCells21Part85 = true := by decide +kernel

private def ramseyCells21Part86 : List (RamseyCell 21) := [
  ⟨(2607/80), [(⟨1, by decide⟩,1), (⟨11, by decide⟩,12), (⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨18, by decide⟩,21), (⟨9, by decide⟩,10), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨17, by decide⟩,20), (⟨20, by decide⟩,24), (⟨13, by decide⟩,15), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6), (⟨12, by decide⟩,14), (⟨16, by decide⟩,19), (⟨4, by decide⟩,5), (⟨3, by decide⟩,4), (⟨19, by decide⟩,23), (⟨2, by decide⟩,3)]⟩,
  ⟨(2283/70), [(⟨1, by decide⟩,1), (⟨11, by decide⟩,12), (⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨18, by decide⟩,21), (⟨9, by decide⟩,10), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨17, by decide⟩,20), (⟨20, by decide⟩,24), (⟨13, by decide⟩,15), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6), (⟨12, by decide⟩,14), (⟨16, by decide⟩,19), (⟨4, by decide⟩,5), (⟨19, by decide⟩,23), (⟨3, by decide⟩,4), (⟨2, by decide⟩,3)]⟩,
  ⟨(327/10), [(⟨1, by decide⟩,1), (⟨11, by decide⟩,12), (⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨18, by decide⟩,21), (⟨9, by decide⟩,10), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨17, by decide⟩,20), (⟨20, by decide⟩,24), (⟨13, by decide⟩,15), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨12, by decide⟩,14), (⟨5, by decide⟩,6), (⟨16, by decide⟩,19), (⟨4, by decide⟩,5), (⟨19, by decide⟩,23), (⟨3, by decide⟩,4), (⟨2, by decide⟩,3)]⟩,
  ⟨(983/30), [(⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨18, by decide⟩,21), (⟨14, by decide⟩,16), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9), (⟨17, by decide⟩,20), (⟨20, by decide⟩,24), (⟨13, by decide⟩,15), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨12, by decide⟩,14), (⟨16, by decide⟩,19), (⟨5, by decide⟩,6), (⟨19, by decide⟩,23), (⟨4, by decide⟩,5), (⟨3, by decide⟩,4), (⟨2, by decide⟩,3), (⟨11, by decide⟩,13), (⟨1, by decide⟩,2)]⟩,
  ⟨(197/6), [(⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨18, by decide⟩,21), (⟨14, by decide⟩,16), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9), (⟨17, by decide⟩,20), (⟨20, by decide⟩,24), (⟨13, by decide⟩,15), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨12, by decide⟩,14), (⟨16, by decide⟩,19), (⟨5, by decide⟩,6), (⟨19, by decide⟩,23), (⟨4, by decide⟩,5), (⟨3, by decide⟩,4), (⟨11, by decide⟩,13), (⟨2, by decide⟩,3), (⟨1, by decide⟩,2)]⟩,
  ⟨(657/20), [(⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨18, by decide⟩,21), (⟨14, by decide⟩,16), (⟨9, by decide⟩,10), (⟨17, by decide⟩,20), (⟨8, by decide⟩,9), (⟨20, by decide⟩,24), (⟨13, by decide⟩,15), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨12, by decide⟩,14), (⟨16, by decide⟩,19), (⟨5, by decide⟩,6), (⟨19, by decide⟩,23), (⟨4, by decide⟩,5), (⟨3, by decide⟩,4), (⟨11, by decide⟩,13), (⟨2, by decide⟩,3), (⟨1, by decide⟩,2)]⟩,
  ⟨(2301/70), [(⟨15, by decide⟩,17), (⟨18, by decide⟩,21), (⟨10, by decide⟩,11), (⟨14, by decide⟩,16), (⟨9, by decide⟩,10), (⟨17, by decide⟩,20), (⟨20, by decide⟩,24), (⟨8, by decide⟩,9), (⟨13, by decide⟩,15), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨16, by decide⟩,19), (⟨12, by decide⟩,14), (⟨5, by decide⟩,6), (⟨19, by decide⟩,23), (⟨4, by decide⟩,5), (⟨3, by decide⟩,4), (⟨11, by decide⟩,13), (⟨2, by decide⟩,3), (⟨1, by decide⟩,2)]⟩,
  ⟨(329/10), [(⟨15, by decide⟩,17), (⟨18, by decide⟩,21), (⟨10, by decide⟩,11), (⟨14, by decide⟩,16), (⟨9, by decide⟩,10), (⟨17, by decide⟩,20), (⟨20, by decide⟩,24), (⟨8, by decide⟩,9), (⟨13, by decide⟩,15), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨16, by decide⟩,19), (⟨12, by decide⟩,14), (⟨19, by decide⟩,23), (⟨5, by decide⟩,6), (⟨4, by decide⟩,5), (⟨3, by decide⟩,4), (⟨11, by decide⟩,13), (⟨2, by decide⟩,3), (⟨1, by decide⟩,2)]⟩,
  ⟨(1152/35), [(⟨18, by decide⟩,21), (⟨10, by decide⟩,11), (⟨14, by decide⟩,16), (⟨9, by decide⟩,10), (⟨20, by decide⟩,24), (⟨17, by decide⟩,20), (⟨8, by decide⟩,9), (⟨13, by decide⟩,15), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨16, by decide⟩,19), (⟨12, by decide⟩,14), (⟨19, by decide⟩,23), (⟨5, by decide⟩,6), (⟨4, by decide⟩,5), (⟨3, by decide⟩,4), (⟨11, by decide⟩,13), (⟨2, by decide⟩,3), (⟨1, by decide⟩,2), (⟨15, by decide⟩,18)]⟩,
  ⟨(1317/40), [(⟨18, by decide⟩,21), (⟨10, by decide⟩,11), (⟨14, by decide⟩,16), (⟨9, by decide⟩,10), (⟨20, by decide⟩,24), (⟨17, by decide⟩,20), (⟨8, by decide⟩,9), (⟨13, by decide⟩,15), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨16, by decide⟩,19), (⟨12, by decide⟩,14), (⟨19, by decide⟩,23), (⟨5, by decide⟩,6), (⟨4, by decide⟩,5), (⟨3, by decide⟩,4), (⟨11, by decide⟩,13), (⟨2, by decide⟩,3), (⟨15, by decide⟩,18), (⟨1, by decide⟩,2)]⟩
]
private theorem ramseyCells21Part86_checked :
    ramseyCellCheck 33 (3/10) (45/7) (1317/40) (⟨0, by decide⟩ : Fin 21) (2277/70)
      ramseyCells21Part86 = true := by decide +kernel

private def ramseyCells21Part87 : List (RamseyCell 21) := [
  ⟨(4287/130), [(⟨18, by decide⟩,21), (⟨10, by decide⟩,11), (⟨14, by decide⟩,16), (⟨9, by decide⟩,10), (⟨20, by decide⟩,24), (⟨17, by decide⟩,20), (⟨8, by decide⟩,9), (⟨13, by decide⟩,15), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨16, by decide⟩,19), (⟨12, by decide⟩,14), (⟨19, by decide⟩,23), (⟨5, by decide⟩,6), (⟨4, by decide⟩,5), (⟨11, by decide⟩,13), (⟨3, by decide⟩,4), (⟨2, by decide⟩,3), (⟨15, by decide⟩,18), (⟨1, by decide⟩,2)]⟩,
  ⟨33, [(⟨18, by decide⟩,21), (⟨10, by decide⟩,11), (⟨14, by decide⟩,16), (⟨9, by decide⟩,10), (⟨20, by decide⟩,24), (⟨17, by decide⟩,20), (⟨8, by decide⟩,9), (⟨13, by decide⟩,15), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨16, by decide⟩,19), (⟨12, by decide⟩,14), (⟨19, by decide⟩,23), (⟨5, by decide⟩,6), (⟨4, by decide⟩,5), (⟨11, by decide⟩,13), (⟨3, by decide⟩,4), (⟨15, by decide⟩,18), (⟨2, by decide⟩,3), (⟨1, by decide⟩,2)]⟩
]
private theorem ramseyCells21Part87_checked :
    ramseyCellCheck 33 (3/10) (45/7) 33 (⟨0, by decide⟩ : Fin 21) (1317/40)
      ramseyCells21Part87 = true := by decide +kernel

private def ramseyCells21Part0Through1 := ramseyCells21Part0 ++ ramseyCells21Part1
private theorem ramseyCells21Part0Through1_checked :
    ramseyCellCheck 33 (3/10) (45/7) (123/170) (⟨0, by decide⟩ : Fin 21) 0
      ramseyCells21Part0Through1 = true :=
  ramseyCellCheck_append ramseyCells21Part0_checked ramseyCells21Part1_checked

private def ramseyCells21Part2Through3 := ramseyCells21Part2 ++ ramseyCells21Part3
private theorem ramseyCells21Part2Through3_checked :
    ramseyCellCheck 33 (3/10) (45/7) (4/3) (⟨0, by decide⟩ : Fin 21) (123/170)
      ramseyCells21Part2Through3 = true :=
  ramseyCellCheck_append ramseyCells21Part2_checked ramseyCells21Part3_checked

private def ramseyCells21Part4Through5 := ramseyCells21Part4 ++ ramseyCells21Part5
private theorem ramseyCells21Part4Through5_checked :
    ramseyCellCheck 33 (3/10) (45/7) (351/170) (⟨0, by decide⟩ : Fin 21) (4/3)
      ramseyCells21Part4Through5 = true :=
  ramseyCellCheck_append ramseyCells21Part4_checked ramseyCells21Part5_checked

private def ramseyCells21Part6Through7 := ramseyCells21Part6 ++ ramseyCells21Part7
private theorem ramseyCells21Part6Through7_checked :
    ramseyCellCheck 33 (3/10) (45/7) (99/35) (⟨0, by decide⟩ : Fin 21) (351/170)
      ramseyCells21Part6Through7 = true :=
  ramseyCellCheck_append ramseyCells21Part6_checked ramseyCells21Part7_checked

private def ramseyCells21Part8Through9 := ramseyCells21Part8 ++ ramseyCells21Part9
private theorem ramseyCells21Part8Through9_checked :
    ramseyCellCheck 33 (3/10) (45/7) (7/2) (⟨0, by decide⟩ : Fin 21) (99/35)
      ramseyCells21Part8Through9 = true :=
  ramseyCellCheck_append ramseyCells21Part8_checked ramseyCells21Part9_checked

private def ramseyCells21Part10Through11 := ramseyCells21Part10 ++ ramseyCells21Part11
private theorem ramseyCells21Part10Through11_checked :
    ramseyCellCheck 33 (3/10) (45/7) (43/10) (⟨0, by decide⟩ : Fin 21) (7/2)
      ramseyCells21Part10Through11 = true :=
  ramseyCellCheck_append ramseyCells21Part10_checked ramseyCells21Part11_checked

private def ramseyCells21Part12Through13 := ramseyCells21Part12 ++ ramseyCells21Part13
private theorem ramseyCells21Part12Through13_checked :
    ramseyCellCheck 33 (3/10) (45/7) 5 (⟨0, by decide⟩ : Fin 21) (43/10)
      ramseyCells21Part12Through13 = true :=
  ramseyCellCheck_append ramseyCells21Part12_checked ramseyCells21Part13_checked

private def ramseyCells21Part14Through15 := ramseyCells21Part14 ++ ramseyCells21Part15
private theorem ramseyCells21Part14Through15_checked :
    ramseyCellCheck 33 (3/10) (45/7) (231/40) (⟨0, by decide⟩ : Fin 21) 5
      ramseyCells21Part14Through15 = true :=
  ramseyCellCheck_append ramseyCells21Part14_checked ramseyCells21Part15_checked

private def ramseyCells21Part16Through17 := ramseyCells21Part16 ++ ramseyCells21Part17
private theorem ramseyCells21Part16Through17_checked :
    ramseyCellCheck 33 (3/10) (45/7) (129/20) (⟨0, by decide⟩ : Fin 21) (231/40)
      ramseyCells21Part16Through17 = true :=
  ramseyCellCheck_append ramseyCells21Part16_checked ramseyCells21Part17_checked

private def ramseyCells21Part18Through19 := ramseyCells21Part18 ++ ramseyCells21Part19
private theorem ramseyCells21Part18Through19_checked :
    ramseyCellCheck 33 (3/10) (45/7) (143/20) (⟨0, by decide⟩ : Fin 21) (129/20)
      ramseyCells21Part18Through19 = true :=
  ramseyCellCheck_append ramseyCells21Part18_checked ramseyCells21Part19_checked

private def ramseyCells21Part20Through21 := ramseyCells21Part20 ++ ramseyCells21Part21
private theorem ramseyCells21Part20Through21_checked :
    ramseyCellCheck 33 (3/10) (45/7) (627/80) (⟨0, by decide⟩ : Fin 21) (143/20)
      ramseyCells21Part20Through21 = true :=
  ramseyCellCheck_append ramseyCells21Part20_checked ramseyCells21Part21_checked

private def ramseyCells21Part22Through23 := ramseyCells21Part22 ++ ramseyCells21Part23
private theorem ramseyCells21Part22Through23_checked :
    ramseyCellCheck 33 (3/10) (45/7) (43/5) (⟨0, by decide⟩ : Fin 21) (627/80)
      ramseyCells21Part22Through23 = true :=
  ramseyCellCheck_append ramseyCells21Part22_checked ramseyCells21Part23_checked

private def ramseyCells21Part24Through25 := ramseyCells21Part24 ++ ramseyCells21Part25
private theorem ramseyCells21Part24Through25_checked :
    ramseyCellCheck 33 (3/10) (45/7) (139/15) (⟨0, by decide⟩ : Fin 21) (43/5)
      ramseyCells21Part24Through25 = true :=
  ramseyCellCheck_append ramseyCells21Part24_checked ramseyCells21Part25_checked

private def ramseyCells21Part26Through27 := ramseyCells21Part26 ++ ramseyCells21Part27
private theorem ramseyCells21Part26Through27_checked :
    ramseyCellCheck 33 (3/10) (45/7) (399/40) (⟨0, by decide⟩ : Fin 21) (139/15)
      ramseyCells21Part26Through27 = true :=
  ramseyCellCheck_append ramseyCells21Part26_checked ramseyCells21Part27_checked

private def ramseyCells21Part28Through29 := ramseyCells21Part28 ++ ramseyCells21Part29
private theorem ramseyCells21Part28Through29_checked :
    ramseyCellCheck 33 (3/10) (45/7) (759/70) (⟨0, by decide⟩ : Fin 21) (399/40)
      ramseyCells21Part28Through29 = true :=
  ramseyCellCheck_append ramseyCells21Part28_checked ramseyCells21Part29_checked

private def ramseyCells21Part30Through31 := ramseyCells21Part30 ++ ramseyCells21Part31
private theorem ramseyCells21Part30Through31_checked :
    ramseyCellCheck 33 (3/10) (45/7) (93/8) (⟨0, by decide⟩ : Fin 21) (759/70)
      ramseyCells21Part30Through31 = true :=
  ramseyCellCheck_append ramseyCells21Part30_checked ramseyCells21Part31_checked

private def ramseyCells21Part32Through33 := ramseyCells21Part32 ++ ramseyCells21Part33
private theorem ramseyCells21Part32Through33_checked :
    ramseyCellCheck 33 (3/10) (45/7) (429/35) (⟨0, by decide⟩ : Fin 21) (93/8)
      ramseyCells21Part32Through33 = true :=
  ramseyCellCheck_append ramseyCells21Part32_checked ramseyCells21Part33_checked

private def ramseyCells21Part34Through35 := ramseyCells21Part34 ++ ramseyCells21Part35
private theorem ramseyCells21Part34Through35_checked :
    ramseyCellCheck 33 (3/10) (45/7) 13 (⟨0, by decide⟩ : Fin 21) (429/35)
      ramseyCells21Part34Through35 = true :=
  ramseyCellCheck_append ramseyCells21Part34_checked ramseyCells21Part35_checked

private def ramseyCells21Part36Through37 := ramseyCells21Part36 ++ ramseyCells21Part37
private theorem ramseyCells21Part36Through37_checked :
    ramseyCellCheck 33 (3/10) (45/7) (963/70) (⟨0, by decide⟩ : Fin 21) 13
      ramseyCells21Part36Through37 = true :=
  ramseyCellCheck_append ramseyCells21Part36_checked ramseyCells21Part37_checked

private def ramseyCells21Part38Through39 := ramseyCells21Part38 ++ ramseyCells21Part39
private theorem ramseyCells21Part38Through39_checked :
    ramseyCellCheck 33 (3/10) (45/7) (289/20) (⟨0, by decide⟩ : Fin 21) (963/70)
      ramseyCells21Part38Through39 = true :=
  ramseyCellCheck_append ramseyCells21Part38_checked ramseyCells21Part39_checked

private def ramseyCells21Part40Through41 := ramseyCells21Part40 ++ ramseyCells21Part41
private theorem ramseyCells21Part40Through41_checked :
    ramseyCellCheck 33 (3/10) (45/7) (2877/190) (⟨0, by decide⟩ : Fin 21) (289/20)
      ramseyCells21Part40Through41 = true :=
  ramseyCellCheck_append ramseyCells21Part40_checked ramseyCells21Part41_checked

private def ramseyCells21Part42Through43 := ramseyCells21Part42 ++ ramseyCells21Part43
private theorem ramseyCells21Part42Through43_checked :
    ramseyCellCheck 33 (3/10) (45/7) (1107/70) (⟨0, by decide⟩ : Fin 21) (2877/190)
      ramseyCells21Part42Through43 = true :=
  ramseyCellCheck_append ramseyCells21Part42_checked ramseyCells21Part43_checked

private def ramseyCells21Part44Through45 := ramseyCells21Part44 ++ ramseyCells21Part45
private theorem ramseyCells21Part44Through45_checked :
    ramseyCellCheck 33 (3/10) (45/7) (2151/130) (⟨0, by decide⟩ : Fin 21) (1107/70)
      ramseyCells21Part44Through45 = true :=
  ramseyCellCheck_append ramseyCells21Part44_checked ramseyCells21Part45_checked

private def ramseyCells21Part46Through47 := ramseyCells21Part46 ++ ramseyCells21Part47
private theorem ramseyCells21Part46Through47_checked :
    ramseyCellCheck 33 (3/10) (45/7) (2247/130) (⟨0, by decide⟩ : Fin 21) (2151/130)
      ramseyCells21Part46Through47 = true :=
  ramseyCellCheck_append ramseyCells21Part46_checked ramseyCells21Part47_checked

private def ramseyCells21Part48Through49 := ramseyCells21Part48 ++ ramseyCells21Part49
private theorem ramseyCells21Part48Through49_checked :
    ramseyCellCheck 33 (3/10) (45/7) (181/10) (⟨0, by decide⟩ : Fin 21) (2247/130)
      ramseyCells21Part48Through49 = true :=
  ramseyCellCheck_append ramseyCells21Part48_checked ramseyCells21Part49_checked

private def ramseyCells21Part50Through51 := ramseyCells21Part50 ++ ramseyCells21Part51
private theorem ramseyCells21Part50Through51_checked :
    ramseyCellCheck 33 (3/10) (45/7) (75/4) (⟨0, by decide⟩ : Fin 21) (181/10)
      ramseyCells21Part50Through51 = true :=
  ramseyCellCheck_append ramseyCells21Part50_checked ramseyCells21Part51_checked

private def ramseyCells21Part52Through53 := ramseyCells21Part52 ++ ramseyCells21Part53
private theorem ramseyCells21Part52Through53_checked :
    ramseyCellCheck 33 (3/10) (45/7) (3321/170) (⟨0, by decide⟩ : Fin 21) (75/4)
      ramseyCells21Part52Through53 = true :=
  ramseyCellCheck_append ramseyCells21Part52_checked ramseyCells21Part53_checked

private def ramseyCells21Part54Through55 := ramseyCells21Part54 ++ ramseyCells21Part55
private theorem ramseyCells21Part54Through55_checked :
    ramseyCellCheck 33 (3/10) (45/7) (101/5) (⟨0, by decide⟩ : Fin 21) (3321/170)
      ramseyCells21Part54Through55 = true :=
  ramseyCellCheck_append ramseyCells21Part54_checked ramseyCells21Part55_checked

private def ramseyCells21Part56Through57 := ramseyCells21Part56 ++ ramseyCells21Part57
private theorem ramseyCells21Part56Through57_checked :
    ramseyCellCheck 33 (3/10) (45/7) (1461/70) (⟨0, by decide⟩ : Fin 21) (101/5)
      ramseyCells21Part56Through57 = true :=
  ramseyCellCheck_append ramseyCells21Part56_checked ramseyCells21Part57_checked

private def ramseyCells21Part58Through59 := ramseyCells21Part58 ++ ramseyCells21Part59
private theorem ramseyCells21Part58Through59_checked :
    ramseyCellCheck 33 (3/10) (45/7) (43/2) (⟨0, by decide⟩ : Fin 21) (1461/70)
      ramseyCells21Part58Through59 = true :=
  ramseyCellCheck_append ramseyCells21Part58_checked ramseyCells21Part59_checked

private def ramseyCells21Part60Through61 := ramseyCells21Part60 ++ ramseyCells21Part61
private theorem ramseyCells21Part60Through61_checked :
    ramseyCellCheck 33 (3/10) (45/7) (2889/130) (⟨0, by decide⟩ : Fin 21) (43/2)
      ramseyCells21Part60Through61 = true :=
  ramseyCellCheck_append ramseyCells21Part60_checked ramseyCells21Part61_checked

private def ramseyCells21Part62Through63 := ramseyCells21Part62 ++ ramseyCells21Part63
private theorem ramseyCells21Part62Through63_checked :
    ramseyCellCheck 33 (3/10) (45/7) (459/20) (⟨0, by decide⟩ : Fin 21) (2889/130)
      ramseyCells21Part62Through63 = true :=
  ramseyCellCheck_append ramseyCells21Part62_checked ramseyCells21Part63_checked

private def ramseyCells21Part64Through65 := ramseyCells21Part64 ++ ramseyCells21Part65
private theorem ramseyCells21Part64Through65_checked :
    ramseyCellCheck 33 (3/10) (45/7) (473/20) (⟨0, by decide⟩ : Fin 21) (459/20)
      ramseyCells21Part64Through65 = true :=
  ramseyCellCheck_append ramseyCells21Part64_checked ramseyCells21Part65_checked

private def ramseyCells21Part66Through67 := ramseyCells21Part66 ++ ramseyCells21Part67
private theorem ramseyCells21Part66Through67_checked :
    ramseyCellCheck 33 (3/10) (45/7) (1707/70) (⟨0, by decide⟩ : Fin 21) (473/20)
      ramseyCells21Part66Through67 = true :=
  ramseyCellCheck_append ramseyCells21Part66_checked ramseyCells21Part67_checked

private def ramseyCells21Part68Through69 := ramseyCells21Part68 ++ ramseyCells21Part69
private theorem ramseyCells21Part68Through69_checked :
    ramseyCellCheck 33 (3/10) (45/7) (4311/170) (⟨0, by decide⟩ : Fin 21) (1707/70)
      ramseyCells21Part68Through69 = true :=
  ramseyCellCheck_append ramseyCells21Part68_checked ramseyCells21Part69_checked

private def ramseyCells21Part70Through71 := ramseyCells21Part70 ++ ramseyCells21Part71
private theorem ramseyCells21Part70Through71_checked :
    ramseyCellCheck 33 (3/10) (45/7) (263/10) (⟨0, by decide⟩ : Fin 21) (4311/170)
      ramseyCells21Part70Through71 = true :=
  ramseyCellCheck_append ramseyCells21Part70_checked ramseyCells21Part71_checked

private def ramseyCells21Part72Through73 := ramseyCells21Part72 ++ ramseyCells21Part73
private theorem ramseyCells21Part72Through73_checked :
    ramseyCellCheck 33 (3/10) (45/7) (559/20) (⟨0, by decide⟩ : Fin 21) (263/10)
      ramseyCells21Part72Through73 = true :=
  ramseyCellCheck_append ramseyCells21Part72_checked ramseyCells21Part73_checked

private def ramseyCells21Part74Through75 := ramseyCells21Part74 ++ ramseyCells21Part75
private theorem ramseyCells21Part74Through75_checked :
    ramseyCellCheck 33 (3/10) (45/7) (144/5) (⟨0, by decide⟩ : Fin 21) (559/20)
      ramseyCells21Part74Through75 = true :=
  ramseyCellCheck_append ramseyCells21Part74_checked ramseyCells21Part75_checked

private def ramseyCells21Part76Through77 := ramseyCells21Part76 ++ ramseyCells21Part77
private theorem ramseyCells21Part76Through77_checked :
    ramseyCellCheck 33 (3/10) (45/7) (893/30) (⟨0, by decide⟩ : Fin 21) (144/5)
      ramseyCells21Part76Through77 = true :=
  ramseyCellCheck_append ramseyCells21Part76_checked ramseyCells21Part77_checked

private def ramseyCells21Part78Through79 := ramseyCells21Part78 ++ ramseyCells21Part79
private theorem ramseyCells21Part78Through79_checked :
    ramseyCellCheck 33 (3/10) (45/7) (61/2) (⟨0, by decide⟩ : Fin 21) (893/30)
      ramseyCells21Part78Through79 = true :=
  ramseyCellCheck_append ramseyCells21Part78_checked ramseyCells21Part79_checked

private def ramseyCells21Part80Through81 := ramseyCells21Part80 ++ ramseyCells21Part81
private theorem ramseyCells21Part80Through81_checked :
    ramseyCellCheck 33 (3/10) (45/7) (2181/70) (⟨0, by decide⟩ : Fin 21) (61/2)
      ramseyCells21Part80Through81 = true :=
  ramseyCellCheck_append ramseyCells21Part80_checked ramseyCells21Part81_checked

private def ramseyCells21Part82Through83 := ramseyCells21Part82 ++ ramseyCells21Part83
private theorem ramseyCells21Part82Through83_checked :
    ramseyCellCheck 33 (3/10) (45/7) (6063/190) (⟨0, by decide⟩ : Fin 21) (2181/70)
      ramseyCells21Part82Through83 = true :=
  ramseyCellCheck_append ramseyCells21Part82_checked ramseyCells21Part83_checked

private def ramseyCells21Part84Through85 := ramseyCells21Part84 ++ ramseyCells21Part85
private theorem ramseyCells21Part84Through85_checked :
    ramseyCellCheck 33 (3/10) (45/7) (2277/70) (⟨0, by decide⟩ : Fin 21) (6063/190)
      ramseyCells21Part84Through85 = true :=
  ramseyCellCheck_append ramseyCells21Part84_checked ramseyCells21Part85_checked

private def ramseyCells21Part86Through87 := ramseyCells21Part86 ++ ramseyCells21Part87
private theorem ramseyCells21Part86Through87_checked :
    ramseyCellCheck 33 (3/10) (45/7) 33 (⟨0, by decide⟩ : Fin 21) (2277/70)
      ramseyCells21Part86Through87 = true :=
  ramseyCellCheck_append ramseyCells21Part86_checked ramseyCells21Part87_checked

private def ramseyCells21Part0Through1Through2Through3 := ramseyCells21Part0Through1 ++ ramseyCells21Part2Through3
private theorem ramseyCells21Part0Through1Through2Through3_checked :
    ramseyCellCheck 33 (3/10) (45/7) (4/3) (⟨0, by decide⟩ : Fin 21) 0
      ramseyCells21Part0Through1Through2Through3 = true :=
  ramseyCellCheck_append ramseyCells21Part0Through1_checked ramseyCells21Part2Through3_checked

private def ramseyCells21Part4Through5Through6Through7 := ramseyCells21Part4Through5 ++ ramseyCells21Part6Through7
private theorem ramseyCells21Part4Through5Through6Through7_checked :
    ramseyCellCheck 33 (3/10) (45/7) (99/35) (⟨0, by decide⟩ : Fin 21) (4/3)
      ramseyCells21Part4Through5Through6Through7 = true :=
  ramseyCellCheck_append ramseyCells21Part4Through5_checked ramseyCells21Part6Through7_checked

private def ramseyCells21Part8Through9Through10Through11 := ramseyCells21Part8Through9 ++ ramseyCells21Part10Through11
private theorem ramseyCells21Part8Through9Through10Through11_checked :
    ramseyCellCheck 33 (3/10) (45/7) (43/10) (⟨0, by decide⟩ : Fin 21) (99/35)
      ramseyCells21Part8Through9Through10Through11 = true :=
  ramseyCellCheck_append ramseyCells21Part8Through9_checked ramseyCells21Part10Through11_checked

private def ramseyCells21Part12Through13Through14Through15 := ramseyCells21Part12Through13 ++ ramseyCells21Part14Through15
private theorem ramseyCells21Part12Through13Through14Through15_checked :
    ramseyCellCheck 33 (3/10) (45/7) (231/40) (⟨0, by decide⟩ : Fin 21) (43/10)
      ramseyCells21Part12Through13Through14Through15 = true :=
  ramseyCellCheck_append ramseyCells21Part12Through13_checked ramseyCells21Part14Through15_checked

private def ramseyCells21Part16Through17Through18Through19 := ramseyCells21Part16Through17 ++ ramseyCells21Part18Through19
private theorem ramseyCells21Part16Through17Through18Through19_checked :
    ramseyCellCheck 33 (3/10) (45/7) (143/20) (⟨0, by decide⟩ : Fin 21) (231/40)
      ramseyCells21Part16Through17Through18Through19 = true :=
  ramseyCellCheck_append ramseyCells21Part16Through17_checked ramseyCells21Part18Through19_checked

private def ramseyCells21Part20Through21Through22Through23 := ramseyCells21Part20Through21 ++ ramseyCells21Part22Through23
private theorem ramseyCells21Part20Through21Through22Through23_checked :
    ramseyCellCheck 33 (3/10) (45/7) (43/5) (⟨0, by decide⟩ : Fin 21) (143/20)
      ramseyCells21Part20Through21Through22Through23 = true :=
  ramseyCellCheck_append ramseyCells21Part20Through21_checked ramseyCells21Part22Through23_checked

private def ramseyCells21Part24Through25Through26Through27 := ramseyCells21Part24Through25 ++ ramseyCells21Part26Through27
private theorem ramseyCells21Part24Through25Through26Through27_checked :
    ramseyCellCheck 33 (3/10) (45/7) (399/40) (⟨0, by decide⟩ : Fin 21) (43/5)
      ramseyCells21Part24Through25Through26Through27 = true :=
  ramseyCellCheck_append ramseyCells21Part24Through25_checked ramseyCells21Part26Through27_checked

private def ramseyCells21Part28Through29Through30Through31 := ramseyCells21Part28Through29 ++ ramseyCells21Part30Through31
private theorem ramseyCells21Part28Through29Through30Through31_checked :
    ramseyCellCheck 33 (3/10) (45/7) (93/8) (⟨0, by decide⟩ : Fin 21) (399/40)
      ramseyCells21Part28Through29Through30Through31 = true :=
  ramseyCellCheck_append ramseyCells21Part28Through29_checked ramseyCells21Part30Through31_checked

private def ramseyCells21Part32Through33Through34Through35 := ramseyCells21Part32Through33 ++ ramseyCells21Part34Through35
private theorem ramseyCells21Part32Through33Through34Through35_checked :
    ramseyCellCheck 33 (3/10) (45/7) 13 (⟨0, by decide⟩ : Fin 21) (93/8)
      ramseyCells21Part32Through33Through34Through35 = true :=
  ramseyCellCheck_append ramseyCells21Part32Through33_checked ramseyCells21Part34Through35_checked

private def ramseyCells21Part36Through37Through38Through39 := ramseyCells21Part36Through37 ++ ramseyCells21Part38Through39
private theorem ramseyCells21Part36Through37Through38Through39_checked :
    ramseyCellCheck 33 (3/10) (45/7) (289/20) (⟨0, by decide⟩ : Fin 21) 13
      ramseyCells21Part36Through37Through38Through39 = true :=
  ramseyCellCheck_append ramseyCells21Part36Through37_checked ramseyCells21Part38Through39_checked

private def ramseyCells21Part40Through41Through42Through43 := ramseyCells21Part40Through41 ++ ramseyCells21Part42Through43
private theorem ramseyCells21Part40Through41Through42Through43_checked :
    ramseyCellCheck 33 (3/10) (45/7) (1107/70) (⟨0, by decide⟩ : Fin 21) (289/20)
      ramseyCells21Part40Through41Through42Through43 = true :=
  ramseyCellCheck_append ramseyCells21Part40Through41_checked ramseyCells21Part42Through43_checked

private def ramseyCells21Part44Through45Through46Through47 := ramseyCells21Part44Through45 ++ ramseyCells21Part46Through47
private theorem ramseyCells21Part44Through45Through46Through47_checked :
    ramseyCellCheck 33 (3/10) (45/7) (2247/130) (⟨0, by decide⟩ : Fin 21) (1107/70)
      ramseyCells21Part44Through45Through46Through47 = true :=
  ramseyCellCheck_append ramseyCells21Part44Through45_checked ramseyCells21Part46Through47_checked

private def ramseyCells21Part48Through49Through50Through51 := ramseyCells21Part48Through49 ++ ramseyCells21Part50Through51
private theorem ramseyCells21Part48Through49Through50Through51_checked :
    ramseyCellCheck 33 (3/10) (45/7) (75/4) (⟨0, by decide⟩ : Fin 21) (2247/130)
      ramseyCells21Part48Through49Through50Through51 = true :=
  ramseyCellCheck_append ramseyCells21Part48Through49_checked ramseyCells21Part50Through51_checked

private def ramseyCells21Part52Through53Through54Through55 := ramseyCells21Part52Through53 ++ ramseyCells21Part54Through55
private theorem ramseyCells21Part52Through53Through54Through55_checked :
    ramseyCellCheck 33 (3/10) (45/7) (101/5) (⟨0, by decide⟩ : Fin 21) (75/4)
      ramseyCells21Part52Through53Through54Through55 = true :=
  ramseyCellCheck_append ramseyCells21Part52Through53_checked ramseyCells21Part54Through55_checked

private def ramseyCells21Part56Through57Through58Through59 := ramseyCells21Part56Through57 ++ ramseyCells21Part58Through59
private theorem ramseyCells21Part56Through57Through58Through59_checked :
    ramseyCellCheck 33 (3/10) (45/7) (43/2) (⟨0, by decide⟩ : Fin 21) (101/5)
      ramseyCells21Part56Through57Through58Through59 = true :=
  ramseyCellCheck_append ramseyCells21Part56Through57_checked ramseyCells21Part58Through59_checked

private def ramseyCells21Part60Through61Through62Through63 := ramseyCells21Part60Through61 ++ ramseyCells21Part62Through63
private theorem ramseyCells21Part60Through61Through62Through63_checked :
    ramseyCellCheck 33 (3/10) (45/7) (459/20) (⟨0, by decide⟩ : Fin 21) (43/2)
      ramseyCells21Part60Through61Through62Through63 = true :=
  ramseyCellCheck_append ramseyCells21Part60Through61_checked ramseyCells21Part62Through63_checked

private def ramseyCells21Part64Through65Through66Through67 := ramseyCells21Part64Through65 ++ ramseyCells21Part66Through67
private theorem ramseyCells21Part64Through65Through66Through67_checked :
    ramseyCellCheck 33 (3/10) (45/7) (1707/70) (⟨0, by decide⟩ : Fin 21) (459/20)
      ramseyCells21Part64Through65Through66Through67 = true :=
  ramseyCellCheck_append ramseyCells21Part64Through65_checked ramseyCells21Part66Through67_checked

private def ramseyCells21Part68Through69Through70Through71 := ramseyCells21Part68Through69 ++ ramseyCells21Part70Through71
private theorem ramseyCells21Part68Through69Through70Through71_checked :
    ramseyCellCheck 33 (3/10) (45/7) (263/10) (⟨0, by decide⟩ : Fin 21) (1707/70)
      ramseyCells21Part68Through69Through70Through71 = true :=
  ramseyCellCheck_append ramseyCells21Part68Through69_checked ramseyCells21Part70Through71_checked

private def ramseyCells21Part72Through73Through74Through75 := ramseyCells21Part72Through73 ++ ramseyCells21Part74Through75
private theorem ramseyCells21Part72Through73Through74Through75_checked :
    ramseyCellCheck 33 (3/10) (45/7) (144/5) (⟨0, by decide⟩ : Fin 21) (263/10)
      ramseyCells21Part72Through73Through74Through75 = true :=
  ramseyCellCheck_append ramseyCells21Part72Through73_checked ramseyCells21Part74Through75_checked

private def ramseyCells21Part76Through77Through78Through79 := ramseyCells21Part76Through77 ++ ramseyCells21Part78Through79
private theorem ramseyCells21Part76Through77Through78Through79_checked :
    ramseyCellCheck 33 (3/10) (45/7) (61/2) (⟨0, by decide⟩ : Fin 21) (144/5)
      ramseyCells21Part76Through77Through78Through79 = true :=
  ramseyCellCheck_append ramseyCells21Part76Through77_checked ramseyCells21Part78Through79_checked

private def ramseyCells21Part80Through81Through82Through83 := ramseyCells21Part80Through81 ++ ramseyCells21Part82Through83
private theorem ramseyCells21Part80Through81Through82Through83_checked :
    ramseyCellCheck 33 (3/10) (45/7) (6063/190) (⟨0, by decide⟩ : Fin 21) (61/2)
      ramseyCells21Part80Through81Through82Through83 = true :=
  ramseyCellCheck_append ramseyCells21Part80Through81_checked ramseyCells21Part82Through83_checked

private def ramseyCells21Part84Through85Through86Through87 := ramseyCells21Part84Through85 ++ ramseyCells21Part86Through87
private theorem ramseyCells21Part84Through85Through86Through87_checked :
    ramseyCellCheck 33 (3/10) (45/7) 33 (⟨0, by decide⟩ : Fin 21) (6063/190)
      ramseyCells21Part84Through85Through86Through87 = true :=
  ramseyCellCheck_append ramseyCells21Part84Through85_checked ramseyCells21Part86Through87_checked

private def ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7 := ramseyCells21Part0Through1Through2Through3 ++ ramseyCells21Part4Through5Through6Through7
private theorem ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7_checked :
    ramseyCellCheck 33 (3/10) (45/7) (99/35) (⟨0, by decide⟩ : Fin 21) 0
      ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7 = true :=
  ramseyCellCheck_append ramseyCells21Part0Through1Through2Through3_checked ramseyCells21Part4Through5Through6Through7_checked

private def ramseyCells21Part8Through9Through10Through11Through12Through13Through14Through15 := ramseyCells21Part8Through9Through10Through11 ++ ramseyCells21Part12Through13Through14Through15
private theorem ramseyCells21Part8Through9Through10Through11Through12Through13Through14Through15_checked :
    ramseyCellCheck 33 (3/10) (45/7) (231/40) (⟨0, by decide⟩ : Fin 21) (99/35)
      ramseyCells21Part8Through9Through10Through11Through12Through13Through14Through15 = true :=
  ramseyCellCheck_append ramseyCells21Part8Through9Through10Through11_checked ramseyCells21Part12Through13Through14Through15_checked

private def ramseyCells21Part16Through17Through18Through19Through20Through21Through22Through23 := ramseyCells21Part16Through17Through18Through19 ++ ramseyCells21Part20Through21Through22Through23
private theorem ramseyCells21Part16Through17Through18Through19Through20Through21Through22Through23_checked :
    ramseyCellCheck 33 (3/10) (45/7) (43/5) (⟨0, by decide⟩ : Fin 21) (231/40)
      ramseyCells21Part16Through17Through18Through19Through20Through21Through22Through23 = true :=
  ramseyCellCheck_append ramseyCells21Part16Through17Through18Through19_checked ramseyCells21Part20Through21Through22Through23_checked

private def ramseyCells21Part24Through25Through26Through27Through28Through29Through30Through31 := ramseyCells21Part24Through25Through26Through27 ++ ramseyCells21Part28Through29Through30Through31
private theorem ramseyCells21Part24Through25Through26Through27Through28Through29Through30Through31_checked :
    ramseyCellCheck 33 (3/10) (45/7) (93/8) (⟨0, by decide⟩ : Fin 21) (43/5)
      ramseyCells21Part24Through25Through26Through27Through28Through29Through30Through31 = true :=
  ramseyCellCheck_append ramseyCells21Part24Through25Through26Through27_checked ramseyCells21Part28Through29Through30Through31_checked

private def ramseyCells21Part32Through33Through34Through35Through36Through37Through38Through39 := ramseyCells21Part32Through33Through34Through35 ++ ramseyCells21Part36Through37Through38Through39
private theorem ramseyCells21Part32Through33Through34Through35Through36Through37Through38Through39_checked :
    ramseyCellCheck 33 (3/10) (45/7) (289/20) (⟨0, by decide⟩ : Fin 21) (93/8)
      ramseyCells21Part32Through33Through34Through35Through36Through37Through38Through39 = true :=
  ramseyCellCheck_append ramseyCells21Part32Through33Through34Through35_checked ramseyCells21Part36Through37Through38Through39_checked

private def ramseyCells21Part40Through41Through42Through43Through44Through45Through46Through47 := ramseyCells21Part40Through41Through42Through43 ++ ramseyCells21Part44Through45Through46Through47
private theorem ramseyCells21Part40Through41Through42Through43Through44Through45Through46Through47_checked :
    ramseyCellCheck 33 (3/10) (45/7) (2247/130) (⟨0, by decide⟩ : Fin 21) (289/20)
      ramseyCells21Part40Through41Through42Through43Through44Through45Through46Through47 = true :=
  ramseyCellCheck_append ramseyCells21Part40Through41Through42Through43_checked ramseyCells21Part44Through45Through46Through47_checked

private def ramseyCells21Part48Through49Through50Through51Through52Through53Through54Through55 := ramseyCells21Part48Through49Through50Through51 ++ ramseyCells21Part52Through53Through54Through55
private theorem ramseyCells21Part48Through49Through50Through51Through52Through53Through54Through55_checked :
    ramseyCellCheck 33 (3/10) (45/7) (101/5) (⟨0, by decide⟩ : Fin 21) (2247/130)
      ramseyCells21Part48Through49Through50Through51Through52Through53Through54Through55 = true :=
  ramseyCellCheck_append ramseyCells21Part48Through49Through50Through51_checked ramseyCells21Part52Through53Through54Through55_checked

private def ramseyCells21Part56Through57Through58Through59Through60Through61Through62Through63 := ramseyCells21Part56Through57Through58Through59 ++ ramseyCells21Part60Through61Through62Through63
private theorem ramseyCells21Part56Through57Through58Through59Through60Through61Through62Through63_checked :
    ramseyCellCheck 33 (3/10) (45/7) (459/20) (⟨0, by decide⟩ : Fin 21) (101/5)
      ramseyCells21Part56Through57Through58Through59Through60Through61Through62Through63 = true :=
  ramseyCellCheck_append ramseyCells21Part56Through57Through58Through59_checked ramseyCells21Part60Through61Through62Through63_checked

private def ramseyCells21Part64Through65Through66Through67Through68Through69Through70Through71 := ramseyCells21Part64Through65Through66Through67 ++ ramseyCells21Part68Through69Through70Through71
private theorem ramseyCells21Part64Through65Through66Through67Through68Through69Through70Through71_checked :
    ramseyCellCheck 33 (3/10) (45/7) (263/10) (⟨0, by decide⟩ : Fin 21) (459/20)
      ramseyCells21Part64Through65Through66Through67Through68Through69Through70Through71 = true :=
  ramseyCellCheck_append ramseyCells21Part64Through65Through66Through67_checked ramseyCells21Part68Through69Through70Through71_checked

private def ramseyCells21Part72Through73Through74Through75Through76Through77Through78Through79 := ramseyCells21Part72Through73Through74Through75 ++ ramseyCells21Part76Through77Through78Through79
private theorem ramseyCells21Part72Through73Through74Through75Through76Through77Through78Through79_checked :
    ramseyCellCheck 33 (3/10) (45/7) (61/2) (⟨0, by decide⟩ : Fin 21) (263/10)
      ramseyCells21Part72Through73Through74Through75Through76Through77Through78Through79 = true :=
  ramseyCellCheck_append ramseyCells21Part72Through73Through74Through75_checked ramseyCells21Part76Through77Through78Through79_checked

private def ramseyCells21Part80Through81Through82Through83Through84Through85Through86Through87 := ramseyCells21Part80Through81Through82Through83 ++ ramseyCells21Part84Through85Through86Through87
private theorem ramseyCells21Part80Through81Through82Through83Through84Through85Through86Through87_checked :
    ramseyCellCheck 33 (3/10) (45/7) 33 (⟨0, by decide⟩ : Fin 21) (61/2)
      ramseyCells21Part80Through81Through82Through83Through84Through85Through86Through87 = true :=
  ramseyCellCheck_append ramseyCells21Part80Through81Through82Through83_checked ramseyCells21Part84Through85Through86Through87_checked

private def ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15 := ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7 ++ ramseyCells21Part8Through9Through10Through11Through12Through13Through14Through15
private theorem ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15_checked :
    ramseyCellCheck 33 (3/10) (45/7) (231/40) (⟨0, by decide⟩ : Fin 21) 0
      ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15 = true :=
  ramseyCellCheck_append ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7_checked ramseyCells21Part8Through9Through10Through11Through12Through13Through14Through15_checked

private def ramseyCells21Part16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31 := ramseyCells21Part16Through17Through18Through19Through20Through21Through22Through23 ++ ramseyCells21Part24Through25Through26Through27Through28Through29Through30Through31
private theorem ramseyCells21Part16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31_checked :
    ramseyCellCheck 33 (3/10) (45/7) (93/8) (⟨0, by decide⟩ : Fin 21) (231/40)
      ramseyCells21Part16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31 = true :=
  ramseyCellCheck_append ramseyCells21Part16Through17Through18Through19Through20Through21Through22Through23_checked ramseyCells21Part24Through25Through26Through27Through28Through29Through30Through31_checked

private def ramseyCells21Part32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47 := ramseyCells21Part32Through33Through34Through35Through36Through37Through38Through39 ++ ramseyCells21Part40Through41Through42Through43Through44Through45Through46Through47
private theorem ramseyCells21Part32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47_checked :
    ramseyCellCheck 33 (3/10) (45/7) (2247/130) (⟨0, by decide⟩ : Fin 21) (93/8)
      ramseyCells21Part32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47 = true :=
  ramseyCellCheck_append ramseyCells21Part32Through33Through34Through35Through36Through37Through38Through39_checked ramseyCells21Part40Through41Through42Through43Through44Through45Through46Through47_checked

private def ramseyCells21Part48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63 := ramseyCells21Part48Through49Through50Through51Through52Through53Through54Through55 ++ ramseyCells21Part56Through57Through58Through59Through60Through61Through62Through63
private theorem ramseyCells21Part48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63_checked :
    ramseyCellCheck 33 (3/10) (45/7) (459/20) (⟨0, by decide⟩ : Fin 21) (2247/130)
      ramseyCells21Part48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63 = true :=
  ramseyCellCheck_append ramseyCells21Part48Through49Through50Through51Through52Through53Through54Through55_checked ramseyCells21Part56Through57Through58Through59Through60Through61Through62Through63_checked

private def ramseyCells21Part64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79 := ramseyCells21Part64Through65Through66Through67Through68Through69Through70Through71 ++ ramseyCells21Part72Through73Through74Through75Through76Through77Through78Through79
private theorem ramseyCells21Part64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79_checked :
    ramseyCellCheck 33 (3/10) (45/7) (61/2) (⟨0, by decide⟩ : Fin 21) (459/20)
      ramseyCells21Part64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79 = true :=
  ramseyCellCheck_append ramseyCells21Part64Through65Through66Through67Through68Through69Through70Through71_checked ramseyCells21Part72Through73Through74Through75Through76Through77Through78Through79_checked

private def ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31 := ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15 ++ ramseyCells21Part16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31
private theorem ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31_checked :
    ramseyCellCheck 33 (3/10) (45/7) (93/8) (⟨0, by decide⟩ : Fin 21) 0
      ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31 = true :=
  ramseyCellCheck_append ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15_checked ramseyCells21Part16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31_checked

private def ramseyCells21Part32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63 := ramseyCells21Part32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47 ++ ramseyCells21Part48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63
private theorem ramseyCells21Part32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63_checked :
    ramseyCellCheck 33 (3/10) (45/7) (459/20) (⟨0, by decide⟩ : Fin 21) (93/8)
      ramseyCells21Part32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63 = true :=
  ramseyCellCheck_append ramseyCells21Part32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47_checked ramseyCells21Part48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63_checked

private def ramseyCells21Part64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79Through80Through81Through82Through83Through84Through85Through86Through87 := ramseyCells21Part64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79 ++ ramseyCells21Part80Through81Through82Through83Through84Through85Through86Through87
private theorem ramseyCells21Part64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79Through80Through81Through82Through83Through84Through85Through86Through87_checked :
    ramseyCellCheck 33 (3/10) (45/7) 33 (⟨0, by decide⟩ : Fin 21) (459/20)
      ramseyCells21Part64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79Through80Through81Through82Through83Through84Through85Through86Through87 = true :=
  ramseyCellCheck_append ramseyCells21Part64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79_checked ramseyCells21Part80Through81Through82Through83Through84Through85Through86Through87_checked

private def ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63 := ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31 ++ ramseyCells21Part32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63
private theorem ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63_checked :
    ramseyCellCheck 33 (3/10) (45/7) (459/20) (⟨0, by decide⟩ : Fin 21) 0
      ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63 = true :=
  ramseyCellCheck_append ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31_checked ramseyCells21Part32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63_checked

private def ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63Through64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79Through80Through81Through82Through83Through84Through85Through86Through87 := ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63 ++ ramseyCells21Part64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79Through80Through81Through82Through83Through84Through85Through86Through87
private theorem ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63Through64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79Through80Through81Through82Through83Through84Through85Through86Through87_checked :
    ramseyCellCheck 33 (3/10) (45/7) 33 (⟨0, by decide⟩ : Fin 21) 0
      ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63Through64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79Through80Through81Through82Through83Through84Through85Through86Through87 = true :=
  ramseyCellCheck_append ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63_checked ramseyCells21Part64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79Through80Through81Through82Through83Through84Through85Through86Through87_checked

private theorem ramseyCover21 :
    ramseyLiftCover (↑(33:ℚ)) (↑(3/10:ℚ)) (↑(45/7:ℚ)) 21 :=
  ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 21) rfl ramseyCells21Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63Through64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79Through80Through81Through82Through83Through84Through85Through86Through87_checked

private theorem ramseyNumericLift (k : Fin 21) : ∃ z : ℤ,
    (0 : ℝ) ≤ ramseyLiftValue 33 (3/10) (321/70) (k,z) ∧
    ramseyLiftValue 33 (3/10) (321/70) (k,z) < 33 ∧
    (ramseyLiftValue 33 (3/10) (321/70) (k,z) ≤ 18/7 ∨
      9 ≤ ramseyLiftValue 33 (3/10) (321/70) (k,z)) := by
  fin_cases k
  · refine ⟨0, ?_⟩
    norm_num [ramseyLiftValue]
  · refine ⟨1, ?_⟩
    norm_num [ramseyLiftValue]
  · refine ⟨1, ?_⟩
    norm_num [ramseyLiftValue]
  · refine ⟨1, ?_⟩
    norm_num [ramseyLiftValue]
  · refine ⟨1, ?_⟩
    norm_num [ramseyLiftValue]
  · refine ⟨1, ?_⟩
    norm_num [ramseyLiftValue]
  · refine ⟨2, ?_⟩
    norm_num [ramseyLiftValue]
  · refine ⟨2, ?_⟩
    norm_num [ramseyLiftValue]
  · refine ⟨2, ?_⟩
    norm_num [ramseyLiftValue]
  · refine ⟨2, ?_⟩
    norm_num [ramseyLiftValue]
  · refine ⟨3, ?_⟩
    norm_num [ramseyLiftValue]
  · refine ⟨3, ?_⟩
    norm_num [ramseyLiftValue]
  · refine ⟨3, ?_⟩
    norm_num [ramseyLiftValue]
  · refine ⟨4, ?_⟩
    norm_num [ramseyLiftValue]
  · refine ⟨4, ?_⟩
    norm_num [ramseyLiftValue]
  · refine ⟨5, ?_⟩
    norm_num [ramseyLiftValue]
  · refine ⟨5, ?_⟩
    norm_num [ramseyLiftValue]
  · refine ⟨5, ?_⟩
    norm_num [ramseyLiftValue]
  · refine ⟨6, ?_⟩
    norm_num [ramseyLiftValue]
  · refine ⟨6, ?_⟩
    norm_num [ramseyLiftValue]
  · refine ⟨7, ?_⟩
    norm_num [ramseyLiftValue]

private theorem ramseyNumericGap_lower : 45/7 ≤ ramseyCircleGap 33 21 (3/10) (321/70) := by
  by_contra! h
  rw [ramseyCircleGap_eq_points] at h
  obtain ⟨k,hk,z,hl,hu⟩ := ramseyPoints_coverage (by norm_num : (0:ℝ)<33)
    (by decide : 0 < 21) (fun k => -(3/10 : ℝ)*(k : ℝ)^2-(321/70 : ℝ)*k) (18/7)
  obtain ⟨w,hw₀,hw₁,hw₂⟩ := ramseyNumericLift ⟨k,hk⟩
  dsimp [ramseyLiftValue] at hw₀ hw₁ hw₂
  rcases lt_trichotomy z w with hzw | hzw | hzw
  · have hzw' : (z:ℝ)+1 ≤ w := by exact_mod_cast (show z+1≤w by omega)
    linarith
  · subst z
    rcases hw₂ with hsmall | hlarge <;> linarith
  · have hzw' : (w:ℝ)+1 ≤ z := by exact_mod_cast (show w+1≤z by omega)
    linarith

theorem wishpool_solution : wishpool_target_prop := by
  have hgc : ramseyMaxGap 33 21 (3/10) ≤ 45/7 := by
    have h := ramseyBound_of_numericCover 33 (3/10) (45/7) 21 (by norm_num)
      (by decide) (by norm_num) ramseyCover21
    norm_num at h
    exact h
  have hB : BddAbove (Set.range (ramseyCircleGap 33 21 (3/10))) :=
    ⟨33,by rintro _ ⟨b,rfl⟩; exact ramseyCircleGap_le (by norm_num) (by decide) _ _⟩
  have hge : 45/7 ≤ ramseyMaxGap 33 21 (3/10) :=
    ramseyNumericGap_lower.trans (le_csSup hB ⟨321/70,rfl⟩)
  have he := hgc.antisymm hge
  refine ⟨he,fun u hu => ?_⟩
  have habs : |u-(3/10:ℝ)| ≤ 11/700 := abs_le.mpr
    ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hg := ramseyMaxGap_le_add (by norm_num : (0:ℝ)<33) (by decide : 0<21) (3/10) u
  rw [he] at hg
  norm_num at hg
  linarith
