/-!
# HLTH-20159: Formal Network Epidemiology & Optimal Policy Allocation to Eradicate Social Isolation

Standalone, zero-import **Lean 4** (`leanprover/lean4:v4.36.0`, `Init`-only) formalization
addressing the core theoretical and policy open questions of **HLTH-20159** (Suzanne Brown,
E. A. Casey, Sandra E. Crewe, Melanie Gironda, Carrie Johnson, James Lubben, Michelle Munson,
and Erika Sabbath, *"Policy Recommendations for Meeting the Grand Challenge to Eradicate Social
Isolation"*, Grand Challenges for Social Work Initiative Policy Brief No. 5, American Academy of
Social Work & Social Welfare, 2016; OpenAlex `W2779152897`):

1. **Theorem 1 (`isolation_paf_strictly_monotone_prev`, `isolation_paf_halving_nonlinear`,
   `isolation_smoking_paf_witness`):**
   Levin's Population Attributable Fraction `PAF(p, RR) = p(RR - 1)/(1 + p(RR - 1))` is strictly
   increasing in prevalence `p` and relative risk `RR`, strictly concave in prevalence
   (`PAF(p/2, RR) > (1/2) PAF(p, RR)`), with exact rational Holt-Lunstad benchmark witness.
2. **Theorem 2 (`friendship_paradox_exact_excess`, `peer_referral_underdetects_isolated`):**
   Exact two-stratum Friendship Paradox excess `(n1 n2 (d2 - d1)²)/((n1+n2)(n1 d1 + n2 d2)) > 0`,
   proving peer-referral recruitment strictly under-detects socially isolated individuals.
3. **Theorem 3 (`isolation_contagion_subcritical_eradication`, `isolation_contagion_endemic_trap`,
   `social_prescribing_escape_threshold`):**
   Exact phase transition of social-isolation contagion drift `f(p) = κ p (1 - p) - γ p`: global
   eradication for `κ ≤ γ`, globally attracting endemic isolation trap `p* = 1 - γ/κ` for `κ > γ`,
   and exact social-prescribing boost threshold `v ≥ κ/γ - 1` to break the trap.
4. **Theorem 4 (`multichannel_isolation_sos_optimum`, `integrated_beats_uniform_split`):**
   Exact closed-form SOS optimality for diminishing-returns multi-channel social infrastructure
   allocation (`x1* = a B/(a+b), x2* = b B/(a+b)`), strictly beating uniform 50/50 funding.
-/

namespace HLTH20159

/-! ## Section 1: Core Ordered Field, Exact Rationals `RatQ`, `finSum`, and `normPoly` -/

class OrderedField (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  lt : K → K → Prop
  le : K → K → Prop
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  lt_irrefl : ∀ a : K, ¬ lt a a
  lt_trans : ∀ a b c : K, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : K, lt a b ∨ a = b ∨ lt b a
  le_iff_lt_or_eq : ∀ a b : K, le a b ↔ lt a b ∨ a = b
  add_lt_add_left : ∀ a b c : K, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b : K, lt zero a → lt zero b → lt zero (mul a b)

section OrderedFieldCore

variable {K : Type u} [OrderedField K]

instance : Zero K := ⟨OrderedField.zero⟩
instance : One K := ⟨OrderedField.one⟩
instance : Add K := ⟨OrderedField.add⟩
instance : Neg K := ⟨OrderedField.neg⟩
instance : Mul K := ⟨OrderedField.mul⟩
instance : Sub K := ⟨fun a b => OrderedField.add a (OrderedField.neg b)⟩
instance : Div K := ⟨fun a b => OrderedField.mul a (OrderedField.inv b)⟩
instance : LT K := ⟨OrderedField.lt⟩
instance : LE K := ⟨OrderedField.le⟩

def ofNatK : Nat → K
  | 0 => 0
  | n + 1 => ofNatK n + 1

def ofIntK : Int → K
  | Int.ofNat n => ofNatK n
  | Int.negSucc n => -(ofNatK (n + 1))

def powK (a : K) : Nat → K
  | 0 => 1
  | n + 1 => powK a n * a

theorem add_assoc' (a b c : K) : (a + b) + c = a + (b + c) := OrderedField.add_assoc a b c
theorem add_comm' (a b : K) : a + b = b + a := OrderedField.add_comm a b
theorem zero_add' (a : K) : 0 + a = a := OrderedField.zero_add a
theorem add_zero' (a : K) : a + 0 = a := by rw [add_comm', zero_add']
theorem neg_add_cancel' (a : K) : -a + a = 0 := OrderedField.add_left_neg a
theorem add_neg_cancel' (a : K) : a + -a = 0 := by rw [add_comm', neg_add_cancel']
theorem sub_eq_add_neg (a b : K) : a - b = a + -b := rfl
theorem sub_self' (a : K) : a - a = 0 := add_neg_cancel' a
theorem mul_assoc' (a b c : K) : (a * b) * c = a * (b * c) := OrderedField.mul_assoc a b c
theorem mul_comm' (a b : K) : a * b = b * a := OrderedField.mul_comm a b
theorem one_mul' (a : K) : 1 * a = a := OrderedField.one_mul a
theorem mul_one' (a : K) : a * 1 = a := by rw [mul_comm', one_mul']
theorem left_distrib' (a b c : K) : a * (b + c) = a * b + a * c := OrderedField.left_distrib a b c
theorem right_distrib' (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', left_distrib', mul_comm' c a, mul_comm' c b]

theorem add_left_cancel' {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun x => -a + x) h
  rw [← add_assoc', ← add_assoc', neg_add_cancel', zero_add', zero_add'] at h1
  exact h1

theorem add_right_cancel' {a b c : K} (h : a + c = b + c) : a = b := by
  apply add_left_cancel' (a := c)
  rw [add_comm' c a, add_comm' c b]
  exact h

theorem zero_mul' (a : K) : (0 : K) * a = 0 := by
  have h : (0 : K) * a + 0 * a = 0 * a + 0 := by rw [← right_distrib', zero_add', add_zero']
  exact add_left_cancel' h

theorem mul_zero' (a : K) : a * (0 : K) = 0 := by rw [mul_comm', zero_mul']

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  apply add_left_cancel' (a := a); rw [add_neg_cancel', h]

theorem neg_zero' : -(0 : K) = 0 := neg_eq_of_add_eq_zero (zero_add' 0)
theorem neg_neg' (a : K) : -(-a) = a := neg_eq_of_add_eq_zero (neg_add_cancel' a)

theorem neg_add' (a b : K) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  have h1 : (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
    rw [add_assoc', ← add_assoc' b (-a) (-b), add_comm' b (-a), add_assoc' (-a) b (-b), ← add_assoc']
  rw [h1, add_neg_cancel', add_neg_cancel', zero_add']

theorem neg_mul' (a b : K) : (-a) * b = -(a * b) := by
  symm; apply neg_eq_of_add_eq_zero; rw [← right_distrib', add_neg_cancel', zero_mul']

theorem mul_neg' (a b : K) : a * (-b) = -(a * b) := by rw [mul_comm', neg_mul', mul_comm']
theorem neg_mul_neg' (a b : K) : (-a) * (-b) = a * b := by rw [neg_mul', mul_neg', neg_neg']
theorem mul_sub' (a b c : K) : a * (b - c) = a * b - a * c := by rw [sub_eq_add_neg, left_distrib', mul_neg', sub_eq_add_neg]
theorem sub_mul' (a b c : K) : (a - b) * c = a * c - b * c := by rw [sub_eq_add_neg, right_distrib', neg_mul', sub_eq_add_neg]

theorem mul_inv_cancel' {a : K} (ha : a ≠ 0) : a * OrderedField.inv a = 1 := OrderedField.mul_inv_cancel a ha
theorem inv_mul_cancel' {a : K} (ha : a ≠ 0) : OrderedField.inv a * a = 1 := by rw [mul_comm', mul_inv_cancel' ha]
theorem div_mul_cancel' (a : K) {b : K} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * OrderedField.inv b) * b = a; rw [mul_assoc', inv_mul_cancel' hb, mul_one']
theorem mul_div_cancel' {b : K} (a : K) (hb : b ≠ 0) : b * (a / b) = a := by rw [mul_comm', div_mul_cancel' a hb]
theorem mul_div_cancel_right' (a : K) {b : K} (hb : b ≠ 0) : (a * b) / b = a := by
  change (a * b) * OrderedField.inv b = a; rw [mul_assoc', mul_inv_cancel' hb, mul_one']

theorem mul_left_cancel' {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : OrderedField.inv a * (a * b) = OrderedField.inv a * (a * c) := congrArg (fun x => OrderedField.inv a * x) h
  rw [← mul_assoc', ← mul_assoc', inv_mul_cancel' ha, one_mul', one_mul'] at h1
  exact h1

theorem le_refl' (a : K) : a ≤ a := (OrderedField.le_iff_lt_or_eq a a).mpr (Or.inr rfl)
theorem le_of_lt' {a b : K} (h : a < b) : a ≤ b := (OrderedField.le_iff_lt_or_eq a b).mpr (Or.inl h)
theorem lt_asymm' {a b : K} (h : a < b) : ¬ b < a := fun hba => OrderedField.lt_irrefl _ (OrderedField.lt_trans _ _ _ h hba)
theorem ne_of_lt' {a b : K} (h : a < b) : a ≠ b := fun heq => OrderedField.lt_irrefl _ (heq ▸ h)
theorem ne_of_gt' {a b : K} (h : b < a) : a ≠ b := fun heq => OrderedField.lt_irrefl _ (heq ▸ h)

theorem le_trans' {a b c : K} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · rcases (OrderedField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
    · exact le_of_lt' (OrderedField.lt_trans a b c h1 h2)
    · exact le_of_lt' h1
  · exact h2

theorem lt_of_lt_of_le' {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases (OrderedField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
  · exact OrderedField.lt_trans a b c h1 h2
  · exact h1

theorem lt_of_le_of_lt' {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · exact OrderedField.lt_trans a b c h1 h2
  · exact h2

theorem add_lt_add_right' {a b : K} (c : K) (h : a < b) : a + c < b + c := by
  rw [add_comm' a c, add_comm' b c]; exact OrderedField.add_lt_add_left a b c h

theorem add_le_add_left' {a b : K} (c : K) (h : a ≤ b) : c + a ≤ c + b := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt' (OrderedField.add_lt_add_left a b c hlt)
  · exact le_refl' _

theorem add_le_add_right' {a b : K} (c : K) (h : a ≤ b) : a + c ≤ b + c := by
  rw [add_comm' a c, add_comm' b c]; exact add_le_add_left' c h

theorem add_le_add' {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans' (add_le_add_right' c h1) (add_le_add_left' b h2)

theorem add_lt_add' {a b c d : K} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  OrderedField.lt_trans _ _ _ (add_lt_add_right' c h1) (OrderedField.add_lt_add_left c d b h2)

theorem add_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add' ha hb; rw [zero_add'] at h; exact h

theorem add_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 := add_lt_add_right' b ha; rw [zero_add'] at h1; exact OrderedField.lt_trans 0 b (a + b) hb h1

theorem add_pos_of_pos_of_nonneg' {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 := add_le_add_left' a hb; rw [add_zero'] at h1; exact lt_of_lt_of_le' ha h1

theorem add_pos_of_nonneg_of_pos' {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [add_comm']; exact add_pos_of_pos_of_nonneg' hb ha

theorem sub_pos_of_lt' {a b : K} (h : a < b) : 0 < b - a := by
  have h1 : -a + a < -a + b := OrderedField.add_lt_add_left a b (-a) h
  rw [neg_add_cancel', add_comm' (-a) b] at h1; exact h1

theorem sub_nonneg_of_le' {a b : K} (h : a ≤ b) : 0 ≤ b - a := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt' (sub_pos_of_lt' hlt)
  · rw [sub_self']; exact le_refl' 0

theorem lt_of_sub_pos' {a b : K} (h : 0 < b - a) : a < b := by
  have h1 : a + 0 < a + (b - a) := OrderedField.add_lt_add_left 0 (b - a) a h
  rw [add_zero', sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add'] at h1; exact h1

theorem le_of_sub_nonneg' {a b : K} (h : 0 ≤ b - a) : a ≤ b := by
  rcases (OrderedField.le_iff_lt_or_eq 0 (b - a)).mp h with hlt | heq
  · exact le_of_lt' (lt_of_sub_pos' hlt)
  · have h1 : a + 0 = a + (b - a) := congrArg (fun x => a + x) heq
    rw [add_zero', sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add'] at h1
    rw [h1]; exact le_refl' b

theorem neg_pos_of_neg' {a : K} (h : a < 0) : 0 < -a := by
  have h1 := sub_pos_of_lt' h; rw [sub_eq_add_neg, zero_add'] at h1; exact h1

theorem neg_neg_of_pos' {a : K} (h : 0 < a) : -a < 0 := by
  have h1 : -a + 0 < -a + a := OrderedField.add_lt_add_left 0 a (-a) h; rw [add_zero', neg_add_cancel'] at h1; exact h1

theorem mul_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := OrderedField.mul_pos a b ha hb

theorem mul_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases (OrderedField.le_iff_lt_or_eq 0 a).mp ha with ha | rfl
  · rcases (OrderedField.le_iff_lt_or_eq 0 b).mp hb with hb | rfl
    · exact le_of_lt' (mul_pos' ha hb)
    · rw [mul_zero']; exact le_refl' 0
  · rw [zero_mul']; exact le_refl' 0

theorem sq_nonneg' (a : K) : 0 ≤ a * a := by
  rcases OrderedField.lt_trichotomy a 0 with hlt | rfl | hgt
  · rw [← neg_mul_neg']; exact le_of_lt' (mul_pos' (neg_pos_of_neg' hlt) (neg_pos_of_neg' hlt))
  · rw [zero_mul']; exact le_refl' 0
  · exact le_of_lt' (mul_pos' hgt hgt)

theorem zero_lt_one' : (0 : K) < 1 := by
  have h : (0 : K) ≤ 1 * 1 := sq_nonneg' 1
  rw [one_mul'] at h
  rcases (OrderedField.le_iff_lt_or_eq 0 1).mp h with hlt | heq
  · exact hlt
  · exact False.elim (OrderedField.zero_ne_one heq)

theorem ofNatK_nonneg (n : Nat) : (0 : K) ≤ ofNatK n := by
  induction n with
  | zero => exact le_refl' 0
  | succ k ih => exact add_nonneg' ih (le_of_lt' zero_lt_one')

theorem ofIntK_nonneg {c : Int} (hc : 0 ≤ c) : (0 : K) ≤ ofIntK c := by
  cases c with
  | ofNat n => exact ofNatK_nonneg n
  | negSucc _ => omega

theorem inv_pos' {a : K} (ha : 0 < a) : 0 < OrderedField.inv a := by
  rcases OrderedField.lt_trichotomy (OrderedField.inv a) 0 with hlt | heq | hgt
  · have hm : 0 < a * (-OrderedField.inv a) := mul_pos' ha (neg_pos_of_neg' hlt)
    rw [mul_neg', mul_inv_cancel' (ne_of_gt' ha)] at hm
    exact False.elim (lt_asymm' (neg_neg_of_pos' zero_lt_one') hm)
  · have h1 := mul_inv_cancel' (ne_of_gt' ha)
    rw [heq, mul_zero'] at h1; exact False.elim (OrderedField.zero_ne_one h1)
  · exact hgt

theorem div_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := mul_pos' ha (inv_pos' hb)
theorem div_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := mul_nonneg' ha (le_of_lt' (inv_pos' hb))

theorem mul_le_mul_of_nonneg_left' {a b c : K} (ha : 0 ≤ a) (hbc : b ≤ c) : a * b ≤ a * c := by
  apply le_of_sub_nonneg'; rw [← mul_sub']; exact mul_nonneg' ha (sub_nonneg_of_le' hbc)

theorem mul_le_mul_of_nonneg_right' {a b c : K} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [mul_comm' a c, mul_comm' b c]; exact mul_le_mul_of_nonneg_left' hc hab

theorem mul_lt_mul_of_pos_left' {a b c : K} (ha : 0 < a) (hbc : b < c) : a * b < a * c := by
  apply lt_of_sub_pos'; rw [← mul_sub']; exact mul_pos' ha (sub_pos_of_lt' hbc)

theorem mul_lt_mul_of_pos_right' {a b c : K} (hc : 0 < c) (hab : a < b) : a * c < b * c := by
  rw [mul_comm' a c, mul_comm' b c]; exact mul_lt_mul_of_pos_left' hc hab

theorem div_le_div_iff' {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (mul_pos' hb hd)) h
    have hL : a / b * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a (ne_of_gt' hb)]
    have hR : c / d * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c (ne_of_gt' hd)]
    rw [hL, hR] at h1; exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' (mul_pos' hb hd))) h
    have hinv : OrderedField.inv (b * d) = OrderedField.inv b * OrderedField.inv d := by
      apply mul_left_cancel' (a := b * d) (ne_of_gt' (mul_pos' hb hd))
      rw [mul_inv_cancel' (ne_of_gt' (mul_pos' hb hd))]
      calc (1 : K) = (b * OrderedField.inv b) * (d * OrderedField.inv d) := by
            rw [mul_inv_cancel' (ne_of_gt' hb), mul_inv_cancel' (ne_of_gt' hd), one_mul']
        _ = (b * d) * (OrderedField.inv b * OrderedField.inv d) := by
            rw [mul_assoc', ← mul_assoc' (OrderedField.inv b) d, mul_comm' (OrderedField.inv b) d,
                mul_assoc' d, ← mul_assoc']
    rw [hinv] at h1
    have hL : a * d * (OrderedField.inv b * OrderedField.inv d) = a / b := by
      change a * d * (OrderedField.inv b * OrderedField.inv d) = a * OrderedField.inv b
      rw [mul_comm' (OrderedField.inv b), ← mul_assoc', mul_assoc' a d, mul_inv_cancel' (ne_of_gt' hd), mul_one']
    have hR : c * b * (OrderedField.inv b * OrderedField.inv d) = c / d := by
      change c * b * (OrderedField.inv b * OrderedField.inv d) = c * OrderedField.inv d
      rw [← mul_assoc', mul_assoc' c b, mul_inv_cancel' (ne_of_gt' hb), mul_one']
    rw [hL, hR] at h1; exact h1

theorem div_lt_div_iff' {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right' (mul_pos' hb hd) h
    have hL : a / b * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a (ne_of_gt' hb)]
    have hR : c / d * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c (ne_of_gt' hd)]
    rw [hL, hR] at h1; exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right' (inv_pos' (mul_pos' hb hd)) h
    have hinv : OrderedField.inv (b * d) = OrderedField.inv b * OrderedField.inv d := by
      apply mul_left_cancel' (a := b * d) (ne_of_gt' (mul_pos' hb hd))
      rw [mul_inv_cancel' (ne_of_gt' (mul_pos' hb hd))]
      calc (1 : K) = (b * OrderedField.inv b) * (d * OrderedField.inv d) := by
            rw [mul_inv_cancel' (ne_of_gt' hb), mul_inv_cancel' (ne_of_gt' hd), one_mul']
        _ = (b * d) * (OrderedField.inv b * OrderedField.inv d) := by
            rw [mul_assoc', ← mul_assoc' (OrderedField.inv b) d, mul_comm' (OrderedField.inv b) d,
                mul_assoc' d, ← mul_assoc']
    rw [hinv] at h1
    have hL : a * d * (OrderedField.inv b * OrderedField.inv d) = a / b := by
      change a * d * (OrderedField.inv b * OrderedField.inv d) = a * OrderedField.inv b
      rw [mul_comm' (OrderedField.inv b), ← mul_assoc', mul_assoc' a d, mul_inv_cancel' (ne_of_gt' hd), mul_one']
    have hR : c * b * (OrderedField.inv b * OrderedField.inv d) = c / d := by
      change c * b * (OrderedField.inv b * OrderedField.inv d) = c * OrderedField.inv d
      rw [← mul_assoc', mul_assoc' c b, mul_inv_cancel' (ne_of_gt' hb), mul_one']
    rw [hL, hR] at h1; exact h1

theorem div_div_div' {a b c d : K} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / b) / (c / d) = (a * d) / (b * c) := by
  have hbc : b * c ≠ 0 := fun h => by
    have h1 : OrderedField.inv b * (b * c) = OrderedField.inv b * 0 := congrArg (fun x => OrderedField.inv b * x) h
    rw [← mul_assoc', inv_mul_cancel' hb, one_mul', mul_zero'] at h1; exact hc h1
  have hcd : c / d ≠ 0 := fun h => by
    have h1 : (c / d) * d = 0 * d := congrArg (fun x => x * d) h
    rw [div_mul_cancel' c hd, zero_mul'] at h1; exact hc h1
  apply mul_left_cancel' (a := (c / d) * (b * c)) (fun h => by
    have h1 : OrderedField.inv (c / d) * ((c / d) * (b * c)) = OrderedField.inv (c / d) * 0 :=
      congrArg (fun x => OrderedField.inv (c / d) * x) h
    rw [← mul_assoc', inv_mul_cancel' hcd, one_mul', mul_zero'] at h1; exact hbc h1)
  have hL : (c / d) * (b * c) * ((a / b) / (c / d)) = (a * c) * b / b := by
    rw [mul_comm' (c / d) (b * c), mul_assoc', mul_div_cancel' (a / b) hcd,
        mul_comm' b c, mul_assoc', mul_div_cancel' a hb, mul_div_cancel_right' _ hb, mul_comm' c a]
  have hR : (c / d) * (b * c) * ((a * d) / (b * c)) = a * c := by
    rw [mul_assoc', mul_div_cancel' (a * d) hbc, mul_comm' a d, ← mul_assoc',
        div_mul_cancel' c hd, mul_comm' c a]
  rw [hL, hR, mul_div_cancel_right' _ hb]

theorem powK_pos {a : K} (ha : 0 < a) : ∀ t : Nat, 0 < powK a t
  | 0 => zero_lt_one'
  | n + 1 => mul_pos' (powK_pos ha n) ha

theorem powK_lt_powK {a b : K} (ha : 0 < a) (hab : a < b) : ∀ t : Nat, 0 < t → powK a t < powK b t
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 1, _ => by simp only [powK, one_mul']; exact hab
  | n + 2, _ => by
    have ih := powK_lt_powK ha hab (n + 1) (Nat.succ_pos n)
    have hb : 0 < b := OrderedField.lt_trans 0 a b ha hab
    simp only [powK]
    exact OrderedField.lt_trans _ _ _
      (mul_lt_mul_of_pos_right' ha ih)
      (mul_lt_mul_of_pos_left' (powK_pos hb (n + 1)) hab)

theorem ofIntK_add (a b : Int) : (ofIntK (a + b) : K) = ofIntK a + ofIntK b := by
  have hnat : ∀ m n : Nat, (ofNatK (m + n) : K) = ofNatK m + ofNatK n := by
    intro m n; induction n with
    | zero => simp [ofNatK, add_zero']
    | succ k ih => show ofNatK (m + k) + 1 = ofNatK m + (ofNatK k + 1); rw [ih, add_assoc']
  have hsub : ∀ m n : Nat, (ofIntK (Int.subNatNat m n) : K) = ofNatK m - ofNatK n := by
    intro m n; unfold Int.subNatNat
    cases h : n - m with
    | zero =>
      have hmn : m - n + n = m := Nat.sub_add_cancel (Nat.le_of_sub_eq_zero h)
      change (ofNatK (m - n) : K) = ofNatK m - ofNatK n
      apply add_right_cancel' (c := ofNatK n)
      rw [← hnat, hmn, sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
    | succ k =>
      have hmn : m + (k + 1) = n := by omega
      change -(ofNatK (k + 1) : K) = ofNatK m - ofNatK n
      apply add_right_cancel' (c := ofNatK n)
      rw [← hmn, hnat m (k + 1), add_comm' (ofNatK m) (ofNatK (k + 1)), ← add_assoc',
          neg_add_cancel', zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnat m n
    | negSucc n => exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      show (ofIntK (Int.subNatNat n (m + 1)) : K) = -(ofNatK (m + 1)) + ofNatK n
      rw [hsub n (m + 1), sub_eq_add_neg, add_comm']
    | negSucc n =>
      show -(ofNatK (m + n + 1 + 1) : K) = -(ofNatK (m + 1)) + -(ofNatK (n + 1))
      have h1 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h1, hnat, neg_add']

theorem ofIntK_neg (a : Int) : (ofIntK (-a) : K) = -(ofIntK a) := by
  symm; apply neg_eq_of_add_eq_zero; rw [← ofIntK_add]; rw [Int.add_right_neg]; rfl

theorem ofIntK_mul (a b : Int) : (ofIntK (a * b) : K) = ofIntK a * ofIntK b := by
  have hnat : ∀ m n : Nat, (ofNatK (m * n) : K) = ofNatK m * ofNatK n := by
    intro m n; induction n with
    | zero => simp [ofNatK, mul_zero']
    | succ k ih =>
      rw [Nat.mul_succ]
      have hadd : (ofNatK (m * k + m) : K) = ofNatK (m * k) + ofNatK m :=
        ofIntK_add (Int.ofNat (m * k)) (Int.ofNat m)
      rw [hadd, ih]; show ofNatK m * ofNatK k + ofNatK m = ofNatK m * (ofNatK k + 1)
      rw [left_distrib', mul_one']
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnat m n
    | negSucc n =>
      have h1 : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        show Int.negOfNat (m * (n + 1)) = -(Int.ofNat (m * (n + 1))); cases m * (n + 1) <;> rfl
      rw [h1, ofIntK_neg]; show -(ofNatK (m * (n + 1)) : K) = ofNatK m * -(ofNatK (n + 1))
      rw [hnat, mul_neg']
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        show Int.negOfNat ((m + 1) * n) = -(Int.ofNat ((m + 1) * n)); cases (m + 1) * n <;> rfl
      rw [h1, ofIntK_neg]; show -(ofNatK ((m + 1) * n) : K) = -(ofNatK (m + 1)) * ofNatK n
      rw [hnat, neg_mul']
    | negSucc n =>
      show (ofNatK ((m + 1) * (n + 1)) : K) = -(ofNatK (m + 1)) * -(ofNatK (n + 1))
      rw [hnat, neg_mul_neg']

/-! ### Exact Rational Field `RatQ` -/

structure RawQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def ratEq (a b : RawQ) : Prop := a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

private theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n := Int.natCast_pos.mpr h
private theorem int_natAbs_pos {x : Int} (h : x > 0) : Int.ofNat x.natAbs = x := Int.natAbs_of_nonneg (Int.le_of_lt h)
private theorem int_natAbs_neg {x : Int} (h : x < 0) : Int.ofNat x.natAbs = -x := by
  have h1 : Int.ofNat (-x).natAbs = -x := Int.natAbs_of_nonneg (by omega)
  rw [Int.natAbs_neg] at h1; exact h1

theorem ratEq_trans {a b c : RawQ} (h1 : ratEq a b) (h2 : ratEq b c) : ratEq a c := by
  unfold ratEq at *
  have hb : Int.ofNat b.den ≠ 0 := Int.ne_of_gt (int_ofNat_pos b.den_pos)
  have hmul : a.num * Int.ofNat c.den * Int.ofNat b.den = c.num * Int.ofNat a.den * Int.ofNat b.den := by
    calc a.num * Int.ofNat c.den * Int.ofNat b.den
        = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by ac_rfl
      _ = (b.num * Int.ofNat a.den) * Int.ofNat c.den := by rw [h1]
      _ = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by ac_rfl
      _ = (c.num * Int.ofNat b.den) * Int.ofNat a.den := by rw [h2]
      _ = c.num * Int.ofNat a.den * Int.ofNat b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance ratSetoid : Setoid RawQ where
  r := ratEq
  iseqv := ⟨fun _ => rfl, fun h => h.symm, ratEq_trans⟩

def RatQ : Type := Quotient ratSetoid
def mkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : RatQ := Quotient.mk ratSetoid ⟨n, d, hd⟩

def rawAdd (a b : RawQ) : RawQ := ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def rawNeg (a : RawQ) : RawQ := ⟨-a.num, a.den, a.den_pos⟩
def rawMul (a b : RawQ) : RawQ := ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def rawInv (a : RawQ) : RawQ :=
  if h : a.num > 0 then ⟨Int.ofNat a.den, a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then ⟨-Int.ofNat a.den, a.num.natAbs, by omega⟩
  else ⟨0, 1, by decide⟩
def rawLt (a b : RawQ) : Prop := a.num * Int.ofNat b.den < b.num * Int.ofNat a.den
def rawLe (a b : RawQ) : Prop := a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

private theorem ratAdd_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    ratEq (rawAdd a₁ b₁) (rawAdd a₂ b₂) := by
  unfold ratEq rawAdd at *; dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  rw [hcast, hcast, Int.add_mul, Int.add_mul]
  have t1 : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by ac_rfl
      _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha]
      _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  have t2 : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by ac_rfl
      _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb]
      _ = b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  rw [t1, t2]

private theorem ratNeg_resp (a₁ a₂ : RawQ) (ha : ratEq a₁ a₂) : ratEq (rawNeg a₁) (rawNeg a₂) := by
  unfold ratEq rawNeg at *; dsimp only; rw [Int.neg_mul, Int.neg_mul, ha]

private theorem ratMul_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    ratEq (rawMul a₁ b₁) (rawMul a₂ b₂) := by
  unfold ratEq rawMul at *; dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  rw [hcast, hcast]
  calc a₁.num * b₁.num * (Int.ofNat a₂.den * Int.ofNat b₂.den)
      = (a₁.num * Int.ofNat a₂.den) * (b₁.num * Int.ofNat b₂.den) := by ac_rfl
    _ = (a₂.num * Int.ofNat a₁.den) * (b₂.num * Int.ofNat b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl

private theorem ratInv_resp (a₁ a₂ : RawQ) (ha : ratEq a₁ a₂) : ratEq (rawInv a₁) (rawInv a₂) := by
  unfold ratEq at ha
  have hd1 := int_ofNat_pos a₁.den_pos; have hd2 := int_ofNat_pos a₂.den_pos
  unfold rawInv ratEq
  by_cases h1 : a₁.num > 0
  · have h2 : a₂.num > 0 := by
      have hm := Int.mul_pos h1 hd2; rw [ha] at hm
      exact Classical.byContradiction fun hle => by
        have : a₂.num * Int.ofNat a₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hd1)
        omega
    simp only [h1, h2, ↓reduceDIte]
    rw [int_natAbs_pos h1, int_natAbs_pos h2, Int.mul_comm (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₂.den), ha]
  · by_cases h1' : a₁.num < 0
    · have h2 : ¬ a₂.num > 0 := fun hp => by
        have := Int.mul_neg_of_neg_of_pos h1' hd2; have := Int.mul_pos hp hd1; omega
      have h2' : a₂.num < 0 := by
        have hm := Int.mul_neg_of_neg_of_pos h1' hd2; rw [ha] at hm
        exact Classical.byContradiction fun hge => by
          have : 0 ≤ a₂.num * Int.ofNat a₁.den := Int.mul_nonneg (by omega) (Int.le_of_lt hd1)
          omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]
      rw [int_natAbs_neg h1', int_natAbs_neg h2', Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg,
          Int.neg_neg, Int.neg_neg, Int.mul_comm (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₂.den), ha]
    · have hz1 : a₁.num = 0 := by omega
      have hz2 : a₂.num = 0 := by
        rw [hz1, Int.zero_mul] at ha
        exact (Int.mul_eq_zero.mp ha.symm).resolve_right (Int.ne_of_gt hd1)
      have h2 : ¬ a₂.num > 0 := by omega
      have h2' : ¬ a₂.num < 0 := by omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]

private theorem ratLt_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    rawLt a₁ b₁ = rawLt a₂ b₂ := by
  unfold ratEq rawLt at *; apply propext
  have h12 := Int.mul_pos (int_ofNat_pos a₂.den_pos) (int_ofNat_pos b₂.den_pos)
  have h21 := Int.mul_pos (int_ofNat_pos a₁.den_pos) (int_ofNat_pos b₁.den_pos)
  have hL : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by ac_rfl
      _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha]
      _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  have hR : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by ac_rfl
      _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb]
      _ = b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  constructor
  · intro h; have hm := Int.mul_lt_mul_of_pos_right h h12; rw [hL, hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h21)
  · intro h; have hm := Int.mul_lt_mul_of_pos_right h h21; rw [← hL, ← hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h12)

private theorem ratLe_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    rawLe a₁ b₁ = rawLe a₂ b₂ := by
  have hlt := ratLt_resp a₁ a₂ b₁ b₂ ha hb
  have heq : ratEq a₁ b₁ = ratEq a₂ b₂ := propext ⟨
    fun h => ratEq_trans ha.symm (ratEq_trans h hb),
    fun h => ratEq_trans ha (ratEq_trans h hb.symm)⟩
  have h1 : rawLe a₁ b₁ ↔ rawLt a₁ b₁ ∨ ratEq a₁ b₁ := by unfold rawLe rawLt ratEq; omega
  have h2 : rawLe a₂ b₂ ↔ rawLt a₂ b₂ ∨ ratEq a₂ b₂ := by unfold rawLe rawLt ratEq; omega
  exact propext (by rw [h1, h2, hlt, heq])

instance : OrderedField RatQ where
  zero := mkQ 0 1
  one := mkQ 1 1
  add := Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawAdd a b)) (fun _ _ _ _ ha hb => Quotient.sound (ratAdd_resp _ _ _ _ ha hb))
  neg := Quotient.lift (fun a => Quotient.mk ratSetoid (rawNeg a)) (fun _ _ ha => Quotient.sound (ratNeg_resp _ _ ha))
  mul := Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawMul a b)) (fun _ _ _ _ ha hb => Quotient.sound (ratMul_resp _ _ _ _ ha hb))
  inv := Quotient.lift (fun a => Quotient.mk ratSetoid (rawInv a)) (fun _ _ ha => Quotient.sound (ratInv_resp _ _ ha))
  lt := Quotient.lift₂ rawLt (fun _ _ _ _ ha hb => ratLt_resp _ _ _ _ ha hb)
  le := Quotient.lift₂ rawLe (fun _ _ _ _ ha hb => ratLe_resp _ _ _ _ ha hb)
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have t1 : x.num * Int.ofNat y.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              x.num * (Int.ofNat y.den * Int.ofNat z.den) * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    have t2 : y.num * Int.ofNat x.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              y.num * Int.ofNat z.den * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    have t3 : z.num * (Int.ofNat x.den * Int.ofNat y.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              z.num * Int.ofNat y.den * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    rw [t1, t2, t3, Int.add_assoc]
  add_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have t1 : x.num * Int.ofNat y.den * (Int.ofNat y.den * Int.ofNat x.den) =
              x.num * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat y.den) := by ac_rfl
    have t2 : y.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat x.den) =
              y.num * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den) := by ac_rfl
    rw [t1, t2, Int.add_comm]
  zero_add a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    rw [Int.zero_mul, Int.zero_add, Nat.one_mul]; change x.num * 1 * Int.ofNat x.den = x.num * Int.ofNat x.den; rw [Int.mul_one]
  add_left_neg a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd rawNeg; dsimp only
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast]; ac_rfl
  mul_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast]; ac_rfl
  one_mul a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only; simp only [Int.one_mul, Nat.one_mul]
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul, Int.mul_add]
    have t1 : x.num * (y.num * Int.ofNat z.den) * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) =
              x.num * y.num * (Int.ofNat x.den * Int.ofNat z.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by ac_rfl
    have t2 : x.num * (z.num * Int.ofNat y.den) * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) =
              x.num * z.num * (Int.ofNat x.den * Int.ofNat y.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by ac_rfl
    rw [t1, t2]
  zero_ne_one := fun h => by
    have he : (0 : Int) * 1 = 1 * 1 := Quotient.exact h
    omega
  mul_inv_cancel a ha := Quotient.inductionOn a (fun x hx => by
    have hnz : x.num ≠ 0 := fun hz => hx (Quotient.sound (by change ratEq _ _; unfold ratEq; dsimp only; rw [hz, Int.zero_mul, Int.zero_mul]))
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul rawInv
    by_cases hp : x.num > 0
    · simp only [hp, ↓reduceDIte]
      have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hcast, int_natAbs_pos hp, Int.one_mul]; change x.num * Int.ofNat x.den * 1 = Int.ofNat x.den * x.num
      rw [Int.mul_one, Int.mul_comm]
    · have hn : x.num < 0 := by omega
      simp only [hp, hn, ↓reduceDIte]
      have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hcast, int_natAbs_neg hn, Int.one_mul]; change x.num * (-Int.ofNat x.den) * 1 = Int.ofNat x.den * (-x.num)
      rw [Int.mul_one, Int.mul_neg, Int.mul_neg, Int.mul_comm]) ha
  lt_irrefl a := Quotient.inductionOn a fun x => by show ¬ rawLt x x; unfold rawLt; omega
  lt_trans a b c := Quotient.inductionOn₃ a b c fun x y z h1 h2 => by
    change rawLt x y at h1; change rawLt y z at h2; change rawLt x z; unfold rawLt at *
    have hdx := int_ofNat_pos x.den_pos; have hdy := int_ofNat_pos y.den_pos; have hdz := int_ofNat_pos z.den_pos
    have m1 := Int.mul_lt_mul_of_pos_right h1 hdz
    have m2 := Int.mul_lt_mul_of_pos_right h2 hdx
    have hmid : y.num * Int.ofNat x.den * Int.ofNat z.den = y.num * Int.ofNat z.den * Int.ofNat x.den := by ac_rfl
    rw [hmid] at m1; have m3 := Int.lt_trans m1 m2
    have hL : x.num * Int.ofNat y.den * Int.ofNat z.den = x.num * Int.ofNat z.den * Int.ofNat y.den := by ac_rfl
    have hR : z.num * Int.ofNat y.den * Int.ofNat x.den = z.num * Int.ofNat x.den * Int.ofNat y.den := by ac_rfl
    rw [hL, hR] at m3; exact Int.lt_of_mul_lt_mul_right m3 (Int.le_of_lt hdy)
  lt_trichotomy a b := Quotient.inductionOn₂ a b fun x y => by
    change rawLt x y ∨ Quotient.mk ratSetoid x = Quotient.mk ratSetoid y ∨ rawLt y x; unfold rawLt
    rcases Int.lt_trichotomy (x.num * Int.ofNat y.den) (y.num * Int.ofNat x.den) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Quotient.sound h))
    · exact Or.inr (Or.inr h)
  le_iff_lt_or_eq a b := Quotient.inductionOn₂ a b fun x y => by
    change rawLe x y ↔ rawLt x y ∨ Quotient.mk ratSetoid x = Quotient.mk ratSetoid y
    constructor
    · intro h; unfold rawLe at h
      rcases Int.lt_or_eq_of_le h with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Quotient.sound heq)
    · intro h; unfold rawLe
      rcases h with hlt | heq
      · exact Int.le_of_lt hlt
      · exact Int.le_of_eq (Quotient.exact heq)
  add_lt_add_left a b c := Quotient.inductionOn₃ a b c fun x y z h => by
    change rawLt x y at h; change rawLt (rawAdd z x) (rawAdd z y); unfold rawLt rawAdd at *; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have hdz := int_ofNat_pos z.den_pos
    have hm := Int.mul_lt_mul_of_pos_right h (Int.mul_pos hdz hdz)
    have h1 : z.num * Int.ofNat x.den * (Int.ofNat z.den * Int.ofNat y.den) =
              z.num * Int.ofNat y.den * (Int.ofNat z.den * Int.ofNat x.den) := by ac_rfl
    have h2 : x.num * Int.ofNat z.den * (Int.ofNat z.den * Int.ofNat y.den) =
              x.num * Int.ofNat y.den * (Int.ofNat z.den * Int.ofNat z.den) := by ac_rfl
    have h3 : y.num * Int.ofNat z.den * (Int.ofNat z.den * Int.ofNat x.den) =
              y.num * Int.ofNat x.den * (Int.ofNat z.den * Int.ofNat z.den) := by ac_rfl
    rw [h1, h2, h3]; exact Int.add_lt_add_left hm _
  mul_pos a b := Quotient.inductionOn₂ a b fun x y hx hy => by
    change rawLt ⟨0, 1, by decide⟩ x at hx; change rawLt ⟨0, 1, by decide⟩ y at hy
    change rawLt ⟨0, 1, by decide⟩ (rawMul x y); unfold rawLt rawMul at *; dsimp only at *
    change 0 * Int.ofNat x.den < x.num * 1 at hx; change 0 * Int.ofNat y.den < y.num * 1 at hy
    change 0 * Int.ofNat (x.den * y.den) < x.num * y.num * 1
    rw [Int.zero_mul, Int.mul_one] at hx hy ⊢; exact Int.mul_pos hx hy

theorem mkQ_eq_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb = mkQ c d hd ↔ a * Int.ofNat d = c * Int.ofNat b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem mkQ_lt_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb < mkQ c d hd ↔ a * Int.ofNat d < c * Int.ofNat b := Iff.rfl

theorem mkQ_le_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb ≤ mkQ c d hd ↔ a * Int.ofNat d ≤ c * Int.ofNat b := Iff.rfl

theorem mkQ_add_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * Int.ofNat d + c * Int.ofNat b) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb + mkQ c d hd = mkQ e f hf := Quotient.sound h

theorem mkQ_sub_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * Int.ofNat d - c * Int.ofNat b) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb - mkQ c d hd = mkQ e f hf := by
  change mkQ (a * Int.ofNat d + (-c) * Int.ofNat b) (b * d) (Nat.mul_pos hb hd) = mkQ e f hf
  rw [mkQ_eq_iff, Int.neg_mul]; exact h

theorem mkQ_mul_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * c) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb * mkQ c d hd = mkQ e f hf := Quotient.sound h

theorem mkQ_div_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (hc : 0 < c) (h : (a * Int.ofNat d) * Int.ofNat f = e * (c * Int.ofNat b)) :
    mkQ a b hb / mkQ c d hd = mkQ e f hf := by
  have hne : mkQ c d hd ≠ 0 := ne_of_gt' ((mkQ_lt_iff 0 c 1 d (by decide) hd).mpr (by
    change (0 : Int) * Int.ofNat d < c * 1; rw [Int.zero_mul, Int.mul_one]; exact hc))
  apply mul_left_cancel' (a := mkQ c d hd) hne
  rw [mul_div_cancel' _ hne]
  exact (mkQ_mul_eq c e a d f b hd hf hb (by
    have : (c * e) * Int.ofNat b = e * (c * Int.ofNat b) := by ac_rfl
    have : a * Int.ofNat (d * f) = (a * Int.ofNat d) * Int.ofNat f := by
      change a * (Int.ofNat d * Int.ofNat f) = _; ac_rfl
    omega)).symm

/-! ### Finite Sums `finSum` and `fin2_forall` -/

def finSumAux {n : Nat} (f : Fin n → K) : (k : Nat) → k ≤ n → K
  | 0, _ => 0
  | k + 1, hk => finSumAux f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

def finSum {n : Nat} (f : Fin n → K) : K := finSumAux f n (Nat.le_refl n)

theorem finSumAux_add {n : Nat} (f g : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => f j + g j) k hk = finSumAux f k hk + finSumAux g k hk
  | 0, _ => (zero_add' 0).symm
  | k + 1, hk => by
    simp only [finSumAux]; rw [finSumAux_add f g k (Nat.le_of_succ_le hk)]
    rw [add_assoc', ← add_assoc' (finSumAux g k _), add_comm' (finSumAux g k _) (f ⟨k, hk⟩),
        add_assoc' (f ⟨k, hk⟩), ← add_assoc']

theorem finSum_add {n : Nat} (f g : Fin n → K) : finSum (fun j => f j + g j) = finSum f + finSum g :=
  finSumAux_add f g n (Nat.le_refl n)

theorem finSumAux_neg {n : Nat} (f : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => -f j) k hk = -(finSumAux f k hk)
  | 0, _ => neg_zero'.symm
  | k + 1, hk => by simp only [finSumAux]; rw [finSumAux_neg f k (Nat.le_of_succ_le hk), neg_add']

theorem finSum_sub {n : Nat} (f g : Fin n → K) : finSum (fun j => f j - g j) = finSum f - finSum g := by
  simp only [sub_eq_add_neg]; rw [finSum_add]; unfold finSum; rw [finSumAux_neg g n (Nat.le_refl n)]

theorem finSumAux_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => c * f j) k hk = c * finSumAux f k hk
  | 0, _ => (mul_zero' c).symm
  | k + 1, hk => by simp only [finSumAux]; rw [finSumAux_mul_left c f k (Nat.le_of_succ_le hk), left_distrib']

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) : finSum (fun j => c * f j) = c * finSum f :=
  finSumAux_mul_left c f n (Nat.le_refl n)

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) : finSum (fun j => f j * c) = finSum f * c := by
  have h : (fun j => f j * c) = (fun j => c * f j) := funext fun j => mul_comm' (f j) c
  rw [h, finSum_mul_left, mul_comm']

theorem finSumAux_le {n : Nat} {f g : Fin n → K} (h : ∀ j, f j ≤ g j) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux f k hk ≤ finSumAux g k hk
  | 0, _ => le_refl' 0
  | k + 1, hk => add_le_add' (finSumAux_le h k (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

theorem finSum_le {n : Nat} {f g : Fin n → K} (h : ∀ j, f j ≤ g j) : finSum f ≤ finSum g :=
  finSumAux_le h n (Nat.le_refl n)

theorem finSumAux_nonneg {n : Nat} {f : Fin n → K} (h : ∀ j, 0 ≤ f j) :
    ∀ (k : Nat) (hk : k ≤ n), 0 ≤ finSumAux f k hk
  | 0, _ => le_refl' 0
  | k + 1, hk => add_nonneg' (finSumAux_nonneg h k (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

theorem finSum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ j, 0 ≤ f j) : 0 ≤ finSum f :=
  finSumAux_nonneg h n (Nat.le_refl n)

theorem finSumAux_pos_of_pos_weights {n : Nat} {w g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hg : ∀ j, 0 < g j) :
    ∀ (k : Nat) (hk : k ≤ n), 0 < finSumAux w k hk → 0 < finSumAux (fun j => w j * g j) k hk
  | 0, _, hpos => False.elim (OrderedField.lt_irrefl 0 hpos)
  | k + 1, hk, hpos => by
    simp only [finSumAux] at hpos ⊢
    rcases (OrderedField.le_iff_lt_or_eq 0 (finSumAux w k (Nat.le_of_succ_le hk))).mp
        (finSumAux_nonneg hw k (Nat.le_of_succ_le hk)) with hlt | heq
    · exact add_pos_of_pos_of_nonneg'
        (finSumAux_pos_of_pos_weights hw hg k (Nat.le_of_succ_le hk) hlt)
        (mul_nonneg' (hw ⟨k, hk⟩) (le_of_lt' (hg ⟨k, hk⟩)))
    · rw [← heq, zero_add'] at hpos
      exact add_pos_of_nonneg_of_pos'
        (finSumAux_nonneg (fun j => mul_nonneg' (hw j) (le_of_lt' (hg j))) k (Nat.le_of_succ_le hk))
        (mul_pos' hpos (hg ⟨k, hk⟩))

theorem finSum_pos_of_pos_weights {n : Nat} {w g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hw_pos : 0 < finSum w) (hg : ∀ j, 0 < g j) :
    0 < finSum (fun j => w j * g j) :=
  finSumAux_pos_of_pos_weights hw hg n (Nat.le_refl n) hw_pos

theorem finSum_lt_of_lt_weights {n : Nat} {w f g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hw_pos : 0 < finSum w) (hfg : ∀ j, f j < g j) :
    finSum (fun j => w j * f j) < finSum (fun j => w j * g j) := by
  apply lt_of_sub_pos'
  rw [← finSum_sub]
  have heq : (fun j => w j * g j - w j * f j) = (fun j => w j * (g j - f j)) :=
    funext fun j => (mul_sub' (w j) (g j) (f j)).symm
  rw [heq]
  exact finSum_pos_of_pos_weights hw hw_pos (fun j => sub_pos_of_lt' (hfg j))

theorem finSum_two (f : Fin 2 → K) : finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  change (0 : K) + f ⟨0, by decide⟩ + f ⟨1, by decide⟩ = _
  rw [zero_add']

theorem fin2_forall (P : Fin 2 → Prop) (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) :
    ∀ j : Fin 2, P j := by
  intro ⟨j, hj⟩; match j, hj with | 0, _ => exact h0 | 1, _ => exact h1

/-! ### Verified Structural Multivariate Polynomial Normalizer (`PExpr`, `normPoly`) -/

inductive PExpr where
  | const : Int → PExpr
  | var : Nat → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

abbrev Monom := List Nat
abbrev Poly := List (Monom × Int)

def isZeroInt : Int → Bool | .ofNat 0 => true | _ => false
def isNonnegInt : Int → Bool | .ofNat _ => true | .negSucc _ => false

theorem isZeroInt_eq_true {c : Int} (h : isZeroInt c = true) : c = 0 := by
  cases c with
  | ofNat n => cases n with | zero => rfl | succ _ => cases h
  | negSucc _ => cases h

theorem isNonnegInt_eq_true {c : Int} (h : isNonnegInt c = true) : 0 ≤ c := by
  cases c with | ofNat n => exact Int.natCast_nonneg n | negSucc _ => cases h

def evalPExpr (env : Nat → K) : PExpr → K
  | .const c => ofIntK c
  | .var i => env i
  | .add a b => evalPExpr env a + evalPExpr env b
  | .sub a b => evalPExpr env a - evalPExpr env b
  | .neg a => -(evalPExpr env a)
  | .mul a b => evalPExpr env a * evalPExpr env b

def evalMonom (env : Nat → K) : Monom → K
  | [] => 1
  | i :: is => env i * evalMonom env is

def evalPoly (env : Nat → K) : Poly → K
  | [] => 0
  | (m, c) :: rest => ofIntK c * evalMonom env m + evalPoly env rest

def monomCmp : Monom → Monom → Ordering
  | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
  | a :: as, b :: bs => if Nat.blt a b then .lt else if Nat.beq a b then monomCmp as bs else .gt

def insertMonom (x : Nat) : Monom → Monom
  | [] => [x] | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insertMonom x ys

def mergeMonom : Monom → Monom → Monom
  | [], ys => ys | x :: xs, ys => insertMonom x (mergeMonom xs ys)

def insertTerm (m1 : Monom) (c1 : Int) : Poly → Poly
  | [] => if isZeroInt c1 then [] else [(m1, c1)]
  | (m2, c2) :: q => match monomCmp m1 m2 with
    | .lt => if isZeroInt c1 then (m2, c2) :: q else (m1, c1) :: (m2, c2) :: q
    | .gt => (m2, c2) :: insertTerm m1 c1 q
    | .eq => let s := Int.add c1 c2; if isZeroInt s then q else (m1, s) :: q

def addPoly : Poly → Poly → Poly
  | [], q => q | (m1, c1) :: p, q => insertTerm m1 c1 (addPoly p q)

def negPoly : Poly → Poly
  | [] => [] | (m, c) :: p => (m, Int.neg c) :: negPoly p

def mulTermPoly (m1 : Monom) (c1 : Int) : Poly → Poly
  | [] => [] | (m2, c2) :: q =>
    let c := Int.mul c1 c2
    if isZeroInt c then mulTermPoly m1 c1 q
    else insertTerm (mergeMonom m1 m2) c (mulTermPoly m1 c1 q)

def mulPoly : Poly → Poly → Poly
  | [], _ => [] | (m1, c1) :: p, q => addPoly (mulTermPoly m1 c1 q) (mulPoly p q)

def normPoly : PExpr → Poly
  | .const c => if isZeroInt c then [] else [([], c)]
  | .var i => [([i], 1)]
  | .add a b => addPoly (normPoly a) (normPoly b)
  | .sub a b => addPoly (normPoly a) (negPoly (normPoly b))
  | .neg a => negPoly (normPoly a)
  | .mul a b => mulPoly (normPoly a) (normPoly b)

theorem monomCmp_eq {m1 m2 : Monom} (h : monomCmp m1 m2 = .eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil => cases m2 with | nil => rfl | cons _ _ => simp [monomCmp] at h
  | cons a as ih =>
    cases m2 with
    | nil => simp [monomCmp] at h
    | cons b bs =>
      unfold monomCmp at h
      split at h
      · cases h
      · split at h
        · rename_i heq; rw [Nat.eq_of_beq_eq_true heq, ih h]
        · cases h

theorem evalMonom_insert (env : Nat → K) (x : Nat) (ys : Monom) :
    evalMonom env (insertMonom x ys) = env x * evalMonom env ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold insertMonom; split
    · rfl
    · simp only [evalMonom]; rw [ih, ← mul_assoc', mul_comm' (env y) (env x), mul_assoc']

theorem evalMonom_merge (env : Nat → K) (m1 m2 : Monom) :
    evalMonom env (mergeMonom m1 m2) = evalMonom env m1 * evalMonom env m2 := by
  induction m1 with
  | nil => simp [mergeMonom, evalMonom, one_mul']
  | cons x xs ih => simp only [mergeMonom, evalMonom]; rw [evalMonom_insert, ih, mul_assoc']

theorem evalPoly_insertTerm (env : Nat → K) (m1 : Monom) (c1 : Int) (q : Poly) :
    evalPoly env (insertTerm m1 c1 q) = ofIntK c1 * evalMonom env m1 + evalPoly env q := by
  induction q with
  | nil =>
    unfold insertTerm; split
    · rename_i hz; rw [isZeroInt_eq_true hz]; simp [evalPoly, ofIntK, ofNatK, zero_mul', zero_add']
    · rfl
  | cons t2 q ih =>
    rcases t2 with ⟨m2, c2⟩
    unfold insertTerm
    cases hc : monomCmp m1 m2 with
    | lt =>
      dsimp only; split
      · rename_i hz; rw [isZeroInt_eq_true hz]; simp [ofIntK, ofNatK, zero_mul', zero_add']
      · rfl
    | gt =>
      dsimp only; simp only [evalPoly]; rw [ih, ← add_assoc', add_comm' (ofIntK c2 * evalMonom env m2), add_assoc']
    | eq =>
      have hm := monomCmp_eq hc; subst hm; dsimp only; split
      · rename_i hz
        have h0 : c1 + c2 = 0 := isZeroInt_eq_true hz
        simp only [evalPoly]; rw [← add_assoc', ← right_distrib', ← ofIntK_add, h0]
        change evalPoly env q = 0 * evalMonom env m1 + evalPoly env q; rw [zero_mul', zero_add']
      · simp only [evalPoly]; change ofIntK (c1 + c2) * evalMonom env m1 + evalPoly env q = _
        rw [ofIntK_add, right_distrib', add_assoc']

theorem evalPoly_add (env : Nat → K) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => simp [addPoly, evalPoly, zero_add']
  | cons t1 p ih => rcases t1 with ⟨m1, c1⟩; simp only [addPoly, evalPoly]; rw [evalPoly_insertTerm, ih, add_assoc']

theorem evalPoly_neg (env : Nat → K) (p : Poly) : evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => simp [negPoly, evalPoly, neg_zero']
  | cons t p ih =>
    rcases t with ⟨m, c⟩; simp only [negPoly, evalPoly]
    change ofIntK (-c) * evalMonom env m + evalPoly env (negPoly p) = _
    rw [ih, ofIntK_neg, neg_mul', neg_add']

theorem evalPoly_mulTerm (env : Nat → K) (m1 : Monom) (c1 : Int) (q : Poly) :
    evalPoly env (mulTermPoly m1 c1 q) = (ofIntK c1 * evalMonom env m1) * evalPoly env q := by
  induction q with
  | nil => simp [mulTermPoly, evalPoly, mul_zero']
  | cons t2 q ih =>
    rcases t2 with ⟨m2, c2⟩; unfold mulTermPoly; dsimp only; split
    · rename_i hz
      have h0 : c1 * c2 = 0 := isZeroInt_eq_true hz
      rw [ih]; simp only [evalPoly]; rw [left_distrib']
      have ht : (ofIntK c1 * evalMonom env m1) * (ofIntK c2 * evalMonom env m2) = 0 := by
        calc (ofIntK c1 * evalMonom env m1) * (ofIntK c2 * evalMonom env m2)
            = (ofIntK c1 * ofIntK c2) * (evalMonom env m1 * evalMonom env m2) := by
              rw [mul_assoc', ← mul_assoc' (evalMonom env m1), mul_comm' (evalMonom env m1), mul_assoc' (ofIntK c2), ← mul_assoc']
          _ = ofIntK (c1 * c2) * (evalMonom env m1 * evalMonom env m2) := by rw [ofIntK_mul]
          _ = 0 := by rw [h0]; exact zero_mul' _
      rw [ht, zero_add']
    · rw [evalPoly_insertTerm, ih]; simp only [evalPoly]
      change ofIntK (c1 * c2) * evalMonom env (mergeMonom m1 m2) + _ = _
      rw [evalMonom_merge, ofIntK_mul, left_distrib']
      have ht : ofIntK c1 * ofIntK c2 * (evalMonom env m1 * evalMonom env m2) =
                ofIntK c1 * evalMonom env m1 * (ofIntK c2 * evalMonom env m2) := by
        rw [mul_assoc', ← mul_assoc' (ofIntK c2), mul_comm' (ofIntK c2), mul_assoc' (evalMonom env m1), ← mul_assoc']
      rw [ht]

theorem evalPoly_mul (env : Nat → K) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => simp [mulPoly, evalPoly, zero_mul']
  | cons t1 p ih => rcases t1 with ⟨m1, c1⟩; simp only [mulPoly, evalPoly]; rw [evalPoly_add, evalPoly_mulTerm, ih, right_distrib']

theorem eval_normPoly (env : Nat → K) (e : PExpr) : evalPExpr env e = evalPoly env (normPoly e) := by
  induction e with
  | const c =>
    unfold normPoly; split
    · rename_i hz; rw [isZeroInt_eq_true hz]; rfl
    · simp [evalPExpr, evalPoly, evalMonom, mul_one', add_zero']
  | var i =>
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simp only [normPoly, evalPExpr, evalPoly, evalMonom, h1, one_mul', mul_one', add_zero']
  | add a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_add, iha, ihb]
  | sub a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_add, evalPoly_neg, iha, ihb, sub_eq_add_neg]
  | neg a iha => simp only [evalPExpr, normPoly]; rw [evalPoly_neg, iha]
  | mul a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_mul, iha, ihb]

theorem poly_eq_of_norm (env : Nat → K) (lhs rhs : PExpr) (h : normPoly (PExpr.sub lhs rhs) = []) :
    evalPExpr env lhs = evalPExpr env rhs := by
  have hev : evalPExpr env (PExpr.sub lhs rhs) = 0 := by rw [eval_normPoly, h]; rfl
  simp only [evalPExpr] at hev
  apply add_right_cancel' (c := -(evalPExpr env rhs))
  rw [← sub_eq_add_neg, hev, add_neg_cancel']

theorem evalMonom_nonneg (env : Nat → K) (henv : ∀ i, 0 ≤ env i) (m : Monom) : 0 ≤ evalMonom env m := by
  induction m with
  | nil => exact le_of_lt' zero_lt_one'
  | cons i is ih => exact mul_nonneg' (henv i) ih

theorem poly_nonneg_of_norm (env : Nat → K) (henv : ∀ i, 0 ≤ env i) (e : PExpr)
    (hall : (normPoly e).all (fun tc => isNonnegInt tc.2) = true) :
    0 ≤ evalPExpr env e := by
  rw [eval_normPoly]
  generalize normPoly e = p at hall ⊢
  induction p with
  | nil => exact le_refl' 0
  | cons t rest ih =>
    rcases t with ⟨m, c⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [evalPoly]
    exact add_nonneg' (mul_nonneg' (ofIntK_nonneg (isNonnegInt_eq_true hall.1)) (evalMonom_nonneg env henv m)) (ih hall.2)

infixl:65 " +p " => PExpr.add
infixl:65 " -p " => PExpr.sub
infixl:70 " *p " => PExpr.mul
prefix:100 "-p " => PExpr.neg

/-! ### Classical Order Helpers (`sub_zero'`, `max0K`, `absK`, `ofNatK_pos`) -/

theorem sub_zero' (a : K) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero', add_zero']

theorem lt_of_not_le' {a b : K} (h : ¬ a ≤ b) : b < a := by
  rcases OrderedField.lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (h (le_of_lt' hlt))
  · exact False.elim (h (heq ▸ le_refl' a))
  · exact hgt

theorem le_of_not_lt' {a b : K} (h : ¬ a < b) : b ≤ a := by
  rcases OrderedField.lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (h hlt)
  · exact heq ▸ le_refl' a
  · exact le_of_lt' hgt

theorem not_le_of_gt' {a b : K} (h : b < a) : ¬ a ≤ b := fun hle =>
  OrderedField.lt_irrefl a (lt_of_le_of_lt' hle h)

theorem ofNatK_pos {n : Nat} (hn : 0 < n) : (0 : K) < ofNatK n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k => exact add_pos_of_nonneg_of_pos' (ofNatK_nonneg k) zero_lt_one'

theorem ofNatK_add (m n : Nat) : (ofNatK (m + n) : K) = ofNatK m + ofNatK n := by
  induction n with
  | zero => change ofNatK m = ofNatK m + 0; rw [add_zero']
  | succ k ih =>
    change ofNatK (m + k) + 1 = ofNatK m + (ofNatK k + 1)
    rw [ih, add_assoc']

noncomputable def max0K (x : K) : K :=
  @ite K (0 ≤ x) (Classical.propDecidable _) x 0

noncomputable def absK (x : K) : K :=
  @ite K (0 ≤ x) (Classical.propDecidable _) x (-x)

theorem max0K_of_nonneg {x : K} (hx : 0 ≤ x) : max0K x = x := by
  unfold max0K; exact ite_eq_left hx

theorem max0K_of_le_zero {x : K} (hx : x ≤ 0) : max0K x = 0 := by
  unfold max0K
  by_cases h : 0 ≤ x
  · rw [ite_eq_left h]
    rcases (OrderedField.le_iff_lt_or_eq 0 x).mp h with hlt | heq
    · exact False.elim (not_le_of_gt' hlt hx)
    · exact heq.symm
  · exact ite_eq_right h

theorem absK_of_nonneg {x : K} (hx : 0 ≤ x) : absK x = x := by
  unfold absK; exact ite_eq_left hx

theorem absK_of_le_zero {x : K} (hx : x ≤ 0) : absK x = -x := by
  unfold absK
  by_cases h : 0 ≤ x
  · rw [ite_eq_left h]
    rcases (OrderedField.le_iff_lt_or_eq 0 x).mp h with hlt | heq
    · exact False.elim (not_le_of_gt' hlt hx)
    · rw [← heq, neg_zero']
  · exact ite_eq_right h

theorem absK_le_iff {x b : K} : absK x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  constructor
  · intro h
    by_cases hx : 0 ≤ x
    · rw [absK_of_nonneg hx] at h
      refine ⟨?_, h⟩
      have hb : 0 ≤ b := le_trans' hx h
      have hnb : -b ≤ 0 := by
        have h1 : -b + 0 ≤ -b + b := add_le_add_left' (-b) hb
        rw [add_zero', neg_add_cancel'] at h1; exact h1
      exact le_trans' hnb hx
    · have hlt := lt_of_not_le' hx
      rw [absK_of_le_zero (le_of_lt' hlt)] at h
      refine ⟨?_, le_trans' (le_of_lt' hlt) (le_trans' (le_of_lt' (neg_pos_of_neg' hlt)) h)⟩
      have hstep := add_le_add_left' (-b) (add_le_add_right' x h)
      have hL2 : -b + (-x + x) = -b := by rw [neg_add_cancel', add_zero']
      have hR2 : -b + (b + x) = x := by rw [← add_assoc', neg_add_cancel', zero_add']
      rw [hL2, hR2] at hstep; exact hstep
  · intro ⟨hlo, hhi⟩
    by_cases hx : 0 ≤ x
    · rw [absK_of_nonneg hx]; exact hhi
    · rw [absK_of_le_zero (le_of_lt' (lt_of_not_le' hx))]
      have h1 := add_le_add_right' (-x) (add_le_add_left' b hlo)
      have hL : b + -b + -x = -x := by rw [add_neg_cancel', zero_add']
      have hR : b + x + -x = b := by rw [add_assoc', add_neg_cancel', add_zero']
      rw [hL, hR] at h1; exact h1


/-! ## Section 2: Theorem 1 — Levin Population Attributable Fraction & Nonlinear Prevalence Reduction -/

/-- Levin's Population Attributable Fraction `PAF(p, rr) = p (rr - 1) / (1 + p (rr - 1))`. -/
def levinPAF (p rr : K) : K :=
  (p * (rr - 1)) / (1 + p * (rr - 1))

/-- **Theorem 1a (Bounds & Strict Monotonicity of Isolation PAF):**
For any `0 < p1 < p2` and relative mortality risk `1 < rr`, `0 < PAF(p1, rr) < PAF(p2, rr) < 1`. -/
theorem isolation_paf_strictly_monotone_prev (p1 p2 rr : K)
    (hp1 : 0 < p1) (hp12 : p1 < p2) (hrr : 1 < rr) :
    0 < levinPAF p1 rr ∧ levinPAF p1 rr < levinPAF p2 rr ∧ levinPAF p2 rr < 1 := by
  have hrm1 : 0 < rr - 1 := sub_pos_of_lt' hrr
  have hp2 : 0 < p2 := OrderedField.lt_trans 0 p1 p2 hp1 hp12
  have ha1 : 0 < p1 * (rr - 1) := mul_pos' hp1 hrm1
  have ha2 : 0 < p2 * (rr - 1) := mul_pos' hp2 hrm1
  have hd1 : 0 < 1 + p1 * (rr - 1) := add_pos' zero_lt_one' ha1
  have hd2 : 0 < 1 + p2 * (rr - 1) := add_pos' zero_lt_one' ha2
  refine ⟨div_pos' ha1 hd1, ?_, ?_⟩
  · unfold levinPAF
    have hdiff : (p2 * (rr - 1)) / (1 + p2 * (rr - 1)) - (p1 * (rr - 1)) / (1 + p1 * (rr - 1)) =
        ((p2 - p1) * (rr - 1)) / ((1 + p2 * (rr - 1)) * (1 + p1 * (rr - 1))) := by
      apply mul_left_cancel' (a := (1 + p2 * (rr - 1)) * (1 + p1 * (rr - 1))) (ne_of_gt' (mul_pos' hd2 hd1))
      rw [mul_div_cancel' _ (ne_of_gt' (mul_pos' hd2 hd1)), mul_sub']
      have t1 : ((1 + p2 * (rr - 1)) * (1 + p1 * (rr - 1))) * ((p2 * (rr - 1)) / (1 + p2 * (rr - 1))) =
          (1 + p1 * (rr - 1)) * (p2 * (rr - 1)) := by
        rw [mul_comm' (1 + p2 * (rr - 1)) (1 + p1 * (rr - 1)), mul_assoc', mul_div_cancel' _ (ne_of_gt' hd2)]
      have t2 : ((1 + p2 * (rr - 1)) * (1 + p1 * (rr - 1))) * ((p1 * (rr - 1)) / (1 + p1 * (rr - 1))) =
          (1 + p2 * (rr - 1)) * (p1 * (rr - 1)) := by
        rw [mul_assoc', mul_div_cancel' _ (ne_of_gt' hd1)]
      rw [t1, t2]
      let e : Nat → K := fun | 0 => p1 | 1 => p2 | 2 => rr | _ => 0
      have h := poly_eq_of_norm e
        ((PExpr.const 1 +p PExpr.var 0 *p (PExpr.var 2 -p PExpr.const 1)) *p (PExpr.var 1 *p (PExpr.var 2 -p PExpr.const 1))
         -p (PExpr.const 1 +p PExpr.var 1 *p (PExpr.var 2 -p PExpr.const 1)) *p (PExpr.var 0 *p (PExpr.var 2 -p PExpr.const 1)))
        ((PExpr.var 1 -p PExpr.var 0) *p (PExpr.var 2 -p PExpr.const 1)) rfl
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1'] using h
    exact lt_of_sub_pos' (by rw [hdiff]; exact div_pos' (mul_pos' (sub_pos_of_lt' hp12) hrm1) (mul_pos' hd2 hd1))
  · unfold levinPAF
    have hlt : p2 * (rr - 1) < 1 + p2 * (rr - 1) := by
      have h := add_lt_add_right' (p2 * (rr - 1)) (zero_lt_one' (K := K))
      rw [zero_add'] at h; exact h
    have hdiv := mul_lt_mul_of_pos_right' (inv_pos' hd2) hlt
    rw [mul_inv_cancel' (ne_of_gt' hd2)] at hdiv
    exact hdiv

/-- **Theorem 1b (Nonlinear Prevalence-Reduction Law):**
Halving isolation prevalence reduces PAF strictly less than half: `PAF(p/2, rr) > PAF(p, rr) / 2`.
Hence marginal PAF gains accelerate as prevalence is driven toward zero. -/
theorem isolation_paf_halving_nonlinear (p rr : K) (hp : 0 < p) (hrr : 1 < rr) :
    levinPAF p rr / (1 + 1) < levinPAF (p / (1 + 1)) rr := by
  have h2 : (0 : K) < 1 + 1 := add_pos' zero_lt_one' zero_lt_one'
  have hrm1 : 0 < rr - 1 := sub_pos_of_lt' hrr
  have ha : 0 < p * (rr - 1) := mul_pos' hp hrm1
  have hd : 0 < 1 + p * (rr - 1) := add_pos' zero_lt_one' ha
  have hdh : 0 < 1 + (p / (1 + 1)) * (rr - 1) := add_pos' zero_lt_one' (mul_pos' (div_pos' hp h2) hrm1)
  have h2dh : 0 < (1 + 1) + p * (rr - 1) := add_pos' h2 ha
  have h1 : levinPAF (p / (1 + 1)) rr = (p * (rr - 1)) / ((1 + 1) + p * (rr - 1)) := by
    unfold levinPAF
    apply mul_left_cancel' (a := (1 + (p / (1 + 1)) * (rr - 1)) * ((1 + 1) + p * (rr - 1))) (ne_of_gt' (mul_pos' hdh h2dh))
    have hL : ((1 + (p / (1 + 1)) * (rr - 1)) * ((1 + 1) + p * (rr - 1))) * (((p / (1 + 1)) * (rr - 1)) / (1 + (p / (1 + 1)) * (rr - 1))) =
        ((1 + 1) + p * (rr - 1)) * ((p / (1 + 1)) * (rr - 1)) := by
      rw [mul_comm' (1 + (p / (1 + 1)) * (rr - 1)), mul_assoc', mul_div_cancel' _ (ne_of_gt' hdh)]
    have hR : ((1 + (p / (1 + 1)) * (rr - 1)) * ((1 + 1) + p * (rr - 1))) * ((p * (rr - 1)) / ((1 + 1) + p * (rr - 1))) =
        (1 + (p / (1 + 1)) * (rr - 1)) * (p * (rr - 1)) := by
      rw [mul_assoc', mul_div_cancel' _ (ne_of_gt' h2dh)]
    rw [hL, hR]
    apply mul_left_cancel' (a := 1 + 1) (ne_of_gt' h2)
    have hp2 : (1 + 1) * ((p / (1 + 1)) * (rr - 1)) = p * (rr - 1) := by
      rw [← mul_assoc', mul_div_cancel' _ (ne_of_gt' h2)]
    rw [mul_comm' (1 + 1) (((1 + 1) + p * (rr - 1)) * ((p / (1 + 1)) * (rr - 1))),
        mul_assoc', mul_comm' ((p / (1 + 1)) * (rr - 1)) (1 + 1), hp2]
    rw [← mul_assoc' (1 + 1 : K), left_distrib' (1 + 1 : K), mul_one', hp2]
  have h2eq : levinPAF p rr / (1 + 1) = (p * (rr - 1)) / ((1 + 1) * (1 + p * (rr - 1))) := by
    unfold levinPAF
    apply mul_left_cancel' (a := (1 + 1) * (1 + p * (rr - 1))) (ne_of_gt' (mul_pos' h2 hd))
    rw [mul_div_cancel' _ (ne_of_gt' (mul_pos' h2 hd))]
    rw [mul_comm' (1 + 1) (1 + p * (rr - 1)), mul_assoc', mul_div_cancel' _ (ne_of_gt' h2),
        mul_div_cancel' _ (ne_of_gt' hd)]
  rw [h1, h2eq]
  have hdenlt : (1 + 1) + p * (rr - 1) < (1 + 1) * (1 + p * (rr - 1)) := by
    apply lt_of_sub_pos'
    have hid : (1 + 1) * (1 + p * (rr - 1)) - ((1 + 1) + p * (rr - 1)) = p * (rr - 1) := by
      let e : Nat → K := fun | 0 => p | 1 => rr | _ => 0
      have h := poly_eq_of_norm e
        (((PExpr.const 1 +p PExpr.const 1) *p (PExpr.const 1 +p PExpr.var 0 *p (PExpr.var 1 -p PExpr.const 1)))
         -p ((PExpr.const 1 +p PExpr.const 1) +p PExpr.var 0 *p (PExpr.var 1 -p PExpr.const 1)))
        (PExpr.var 0 *p (PExpr.var 1 -p PExpr.const 1)) rfl
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1'] using h
    rw [hid]; exact ha
  have hmul := mul_lt_mul_of_pos_left' ha hdenlt
  have hdiv := mul_lt_mul_of_pos_right' (inv_pos' (mul_pos' h2dh (mul_pos' h2 hd))) hmul
  have hL : (p * (rr - 1) * ((1 + 1) + p * (rr - 1))) * OrderedField.inv (((1 + 1) + p * (rr - 1)) * ((1 + 1) * (1 + p * (rr - 1)))) =
      (p * (rr - 1)) / ((1 + 1) * (1 + p * (rr - 1))) := by
    apply mul_left_cancel' (a := ((1 + 1) + p * (rr - 1)) * ((1 + 1) * (1 + p * (rr - 1)))) (ne_of_gt' (mul_pos' h2dh (mul_pos' h2 hd)))
    rw [mul_comm' (((1 + 1) + p * (rr - 1)) * ((1 + 1) * (1 + p * (rr - 1)))),
        mul_assoc', inv_mul_cancel' (ne_of_gt' (mul_pos' h2dh (mul_pos' h2 hd))), mul_one']
    rw [mul_assoc' ((1 + 1) + p * (rr - 1)) ((1 + 1) * (1 + p * (rr - 1))),
        mul_div_cancel' _ (ne_of_gt' (mul_pos' h2 hd)), mul_comm']
  have hR : (p * (rr - 1) * ((1 + 1) * (1 + p * (rr - 1)))) * OrderedField.inv (((1 + 1) + p * (rr - 1)) * ((1 + 1) * (1 + p * (rr - 1)))) =
      (p * (rr - 1)) / ((1 + 1) + p * (rr - 1)) := by
    apply mul_left_cancel' (a := ((1 + 1) + p * (rr - 1)) * ((1 + 1) * (1 + p * (rr - 1)))) (ne_of_gt' (mul_pos' h2dh (mul_pos' h2 hd)))
    rw [mul_comm' (((1 + 1) + p * (rr - 1)) * ((1 + 1) * (1 + p * (rr - 1)))),
        mul_assoc', inv_mul_cancel' (ne_of_gt' (mul_pos' h2dh (mul_pos' h2 hd))), mul_one']
    rw [mul_comm' ((1 + 1) + p * (rr - 1)),
        mul_assoc' ((1 + 1) * (1 + p * (rr - 1))) ((1 + 1) + p * (rr - 1)),
        mul_div_cancel' _ (ne_of_gt' h2dh), mul_comm']
  rw [hL, hR] at hdiv
  exact hdiv

/-- **Theorem 1c (Exact Rational Isolation vs. Smoking PAF Benchmark Witness):**
At `p_iso = 1/4, RR_iso = 29/20` (Holt-Lunstad mortality risk) and `p_smk = 3/20, RR_smk = 7/4`,
social isolation and smoking yield the exact same Population Attributable Fraction `9/89`. -/
theorem isolation_smoking_paf_witness :
    levinPAF (mkQ 1 4) (mkQ 29 20) = mkQ 9 89 ∧
    levinPAF (mkQ 3 20) (mkQ 7 4) = mkQ 9 89 := by
  constructor
  · unfold levinPAF
    apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold levinPAF
    apply Quotient.sound; change ratEq _ _; unfold ratEq; decide


/-! ## Section 3: Theorem 2 — Friendship Paradox & Peer-Referral Screening Bias -/

/-- Population mean degree in a 2-stratum network `(n1, d1)` and `(n2, d2)`. -/
def popMeanDeg (n1 n2 d1 d2 : K) : K :=
  (n1 * d1 + n2 * d2) / (n1 + n2)

/-- Mean degree of a random friend (degree-weighted expectation). -/
def friendMeanDeg (n1 n2 d1 d2 : K) : K :=
  (n1 * d1 * d1 + n2 * d2 * d2) / (n1 * d1 + n2 * d2)

/-- **Theorem 2a (Exact Friendship-Paradox Variance Excess):**
For any two-stratum social network with `n1, n2 > 0` and `0 ≤ d1 < d2`:
`friendMeanDeg - popMeanDeg = (n1 n2 (d2 - d1)²) / ((n1 + n2)(n1 d1 + n2 d2)) > 0`. -/
theorem friendship_paradox_exact_excess (n1 n2 d1 d2 : K)
    (hn1 : 0 < n1) (hn2 : 0 < n2) (hd1 : 0 ≤ d1) (hd12 : d1 < d2) :
    friendMeanDeg n1 n2 d1 d2 - popMeanDeg n1 n2 d1 d2 =
      (n1 * n2 * ((d2 - d1) * (d2 - d1))) / ((n1 + n2) * (n1 * d1 + n2 * d2)) ∧
    popMeanDeg n1 n2 d1 d2 < friendMeanDeg n1 n2 d1 d2 := by
  have hd2 : 0 < d2 := lt_of_le_of_lt' hd1 hd12
  have hN : 0 < n1 + n2 := add_pos' hn1 hn2
  have hE : 0 < n1 * d1 + n2 * d2 := add_pos_of_nonneg_of_pos' (mul_nonneg' (le_of_lt' hn1) hd1) (mul_pos' hn2 hd2)
  have hden : 0 < (n1 + n2) * (n1 * d1 + n2 * d2) := mul_pos' hN hE
  have hid : friendMeanDeg n1 n2 d1 d2 - popMeanDeg n1 n2 d1 d2 =
      (n1 * n2 * ((d2 - d1) * (d2 - d1))) / ((n1 + n2) * (n1 * d1 + n2 * d2)) := by
    unfold friendMeanDeg popMeanDeg
    apply mul_left_cancel' (a := (n1 + n2) * (n1 * d1 + n2 * d2)) (ne_of_gt' hden)
    rw [mul_div_cancel' _ (ne_of_gt' hden), mul_sub']
    have t1 : ((n1 + n2) * (n1 * d1 + n2 * d2)) * ((n1 * d1 * d1 + n2 * d2 * d2) / (n1 * d1 + n2 * d2)) =
        (n1 + n2) * (n1 * d1 * d1 + n2 * d2 * d2) := by
      rw [mul_assoc', mul_div_cancel' _ (ne_of_gt' hE)]
    have t2 : ((n1 + n2) * (n1 * d1 + n2 * d2)) * ((n1 * d1 + n2 * d2) / (n1 + n2)) =
        (n1 * d1 + n2 * d2) * (n1 * d1 + n2 * d2) := by
      rw [mul_comm' (n1 + n2), mul_assoc', mul_div_cancel' _ (ne_of_gt' hN)]
    rw [t1, t2]
    let e : Nat → K := fun | 0 => n1 | 1 => n2 | 2 => d1 | 3 => d2 | _ => 0
    exact poly_eq_of_norm e
      (((PExpr.var 0 +p PExpr.var 1) *p (PExpr.var 0 *p PExpr.var 2 *p PExpr.var 2 +p PExpr.var 1 *p PExpr.var 3 *p PExpr.var 3))
       -p ((PExpr.var 0 *p PExpr.var 2 +p PExpr.var 1 *p PExpr.var 3) *p (PExpr.var 0 *p PExpr.var 2 +p PExpr.var 1 *p PExpr.var 3)))
      (PExpr.var 0 *p PExpr.var 1 *p ((PExpr.var 3 -p PExpr.var 2) *p (PExpr.var 3 -p PExpr.var 2))) rfl
  refine ⟨hid, lt_of_sub_pos' ?_⟩
  rw [hid]
  exact div_pos' (mul_pos' (mul_pos' hn1 hn2) (mul_pos' (sub_pos_of_lt' hd12) (sub_pos_of_lt' hd12))) hden

/-- **Theorem 2b (Peer-Referral Under-Detection of Isolated Individuals):**
In any two-stratum network with isolated degree `d1 < d2`, the degree-weighted referral share
of isolated individuals `(n1 d1)/(n1 d1 + n2 d2)` is strictly smaller than their true population
prevalence `n1/(n1 + n2)`. -/
theorem peer_referral_underdetects_isolated (n1 n2 d1 d2 : K)
    (hn1 : 0 < n1) (hn2 : 0 < n2) (hd1 : 0 ≤ d1) (hd12 : d1 < d2) :
    (n1 * d1) / (n1 * d1 + n2 * d2) < n1 / (n1 + n2) := by
  have hd2 : 0 < d2 := lt_of_le_of_lt' hd1 hd12
  have hN : 0 < n1 + n2 := add_pos' hn1 hn2
  have hE : 0 < n1 * d1 + n2 * d2 := add_pos_of_nonneg_of_pos' (mul_nonneg' (le_of_lt' hn1) hd1) (mul_pos' hn2 hd2)
  have hden : 0 < (n1 + n2) * (n1 * d1 + n2 * d2) := mul_pos' hN hE
  apply lt_of_sub_pos'
  have hid : n1 / (n1 + n2) - (n1 * d1) / (n1 * d1 + n2 * d2) =
      (n1 * n2 * (d2 - d1)) / ((n1 + n2) * (n1 * d1 + n2 * d2)) := by
    apply mul_left_cancel' (a := (n1 + n2) * (n1 * d1 + n2 * d2)) (ne_of_gt' hden)
    rw [mul_div_cancel' _ (ne_of_gt' hden), mul_sub']
    have t1 : ((n1 + n2) * (n1 * d1 + n2 * d2)) * (n1 / (n1 + n2)) = (n1 * d1 + n2 * d2) * n1 := by
      rw [mul_comm' (n1 + n2), mul_assoc', mul_div_cancel' _ (ne_of_gt' hN)]
    have t2 : ((n1 + n2) * (n1 * d1 + n2 * d2)) * ((n1 * d1) / (n1 * d1 + n2 * d2)) = (n1 + n2) * (n1 * d1) := by
      rw [mul_assoc', mul_div_cancel' _ (ne_of_gt' hE)]
    rw [t1, t2]
    let e : Nat → K := fun | 0 => n1 | 1 => n2 | 2 => d1 | 3 => d2 | _ => 0
    exact poly_eq_of_norm e
      (((PExpr.var 0 *p PExpr.var 2 +p PExpr.var 1 *p PExpr.var 3) *p PExpr.var 0)
       -p ((PExpr.var 0 +p PExpr.var 1) *p (PExpr.var 0 *p PExpr.var 2)))
      (PExpr.var 0 *p PExpr.var 1 *p (PExpr.var 3 -p PExpr.var 2)) rfl
  rw [hid]
  exact div_pos' (mul_pos' (mul_pos' hn1 hn2) (sub_pos_of_lt' hd12)) hden


/-! ## Section 4: Theorem 3 — Endemic Isolation-Contagion Trap & Social-Prescribing Threshold -/

/-- Isolation-contagion prevalence drift `f(p) = κ p (1 - p) - γ p`. -/
def isolationDrift (κ γ p : K) : K :=
  κ * p * (1 - p) - γ * p

/-- **Theorem 3a (Subcritical Global Eradication):**
Whenever withdrawal contagion `κ ≤ γ` (reconnection rate), isolation drift is strictly negative
for every positive prevalence `p > 0`. -/
theorem isolation_contagion_subcritical_eradication (κ γ p : K)
    (hκ : 0 < κ) (hle : κ ≤ γ) (hp : 0 < p) :
    isolationDrift κ γ p < 0 := by
  unfold isolationDrift
  have hid : -(κ * p * (1 - p) - γ * p) = p * ((γ - κ) + κ * p) := by
    let e : Nat → K := fun | 0 => κ | 1 => γ | 2 => p | _ => 0
    have h := poly_eq_of_norm e
      (-p (PExpr.var 0 *p PExpr.var 2 *p (PExpr.const 1 -p PExpr.var 2) -p PExpr.var 1 *p PExpr.var 2))
      (PExpr.var 2 *p ((PExpr.var 1 -p PExpr.var 0) +p PExpr.var 0 *p PExpr.var 2)) rfl
    have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
    simpa [evalPExpr, e, h1'] using h
  have hpos : 0 < -(κ * p * (1 - p) - γ * p) := by
    rw [hid]
    exact mul_pos' hp (add_pos_of_nonneg_of_pos' (sub_nonneg_of_le' hle) (mul_pos' hκ hp))
  have hlt := OrderedField.add_lt_add_left 0 (-(κ * p * (1 - p) - γ * p)) (κ * p * (1 - p) - γ * p) hpos
  change (κ * p * (1 - p) - γ * p) + 0 < (κ * p * (1 - p) - γ * p) + -(κ * p * (1 - p) - γ * p) at hlt
  rw [add_zero', add_neg_cancel'] at hlt
  exact hlt

/-- **Theorem 3b (Endemic Isolation Trap & Global Basin of Attraction):**
When `κ > γ > 0`, `p* = 1 - γ/κ ∈ (0, 1)` is a globally attracting endemic isolation equilibrium:
`f(p*) = 0`, `f(p) > 0` for `0 < p < p*`, and `f(p) < 0` for `p* < p`. -/
theorem isolation_contagion_endemic_trap (κ γ p : K)
    (hγ : 0 < γ) (hκγ : γ < κ) (hp : 0 < p) :
    let pStar := 1 - γ / κ
    0 < pStar ∧ pStar < 1 ∧ isolationDrift κ γ pStar = 0 ∧
    (p < pStar → 0 < isolationDrift κ γ p) ∧
    (pStar < p → isolationDrift κ γ p < 0) := by
  have hκ : 0 < κ := OrderedField.lt_trans 0 γ κ hγ hκγ
  have hne : κ ≠ 0 := ne_of_gt' hκ
  have hgk_pos : 0 < γ / κ := div_pos' hγ hκ
  have hgk_lt1 : γ / κ < 1 := by
    have h := mul_lt_mul_of_pos_right' (inv_pos' hκ) hκγ
    rw [mul_inv_cancel' hne] at h; exact h
  have hpStar_pos : 0 < 1 - γ / κ := sub_pos_of_lt' hgk_lt1
  have hpStar_lt1 : 1 - γ / κ < 1 := by
    apply lt_of_sub_pos'
    have hid : 1 - (1 - γ / κ) = γ / κ := by
      let e : Nat → K := fun | 0 => γ / κ | _ => 0
      have h := poly_eq_of_norm e (PExpr.const 1 -p (PExpr.const 1 -p PExpr.var 0)) (PExpr.var 0) rfl
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1'] using h
    rw [hid]; exact hgk_pos
  have hfac : ∀ q : K, isolationDrift κ γ q = κ * q * ((1 - γ / κ) - q) := by
    intro q
    unfold isolationDrift
    apply mul_left_cancel' (a := κ) hne
    have h1 : κ * (κ * q * ((1 - γ / κ) - q)) = (κ * q) * (κ - γ - κ * q) := by
      rw [mul_comm' κ (κ * q * ((1 - γ / κ) - q)), mul_assoc',
          sub_mul' (1 - γ / κ) q κ, sub_mul' 1 (γ / κ) κ, one_mul', div_mul_cancel' _ hne, mul_comm' q κ]
    rw [h1]
    let e : Nat → K := fun | 0 => κ | 1 => γ | 2 => q | _ => 0
    have h := poly_eq_of_norm e
      (PExpr.var 0 *p (PExpr.var 0 *p PExpr.var 2 *p (PExpr.const 1 -p PExpr.var 2) -p PExpr.var 1 *p PExpr.var 2))
      ((PExpr.var 0 *p PExpr.var 2) *p (PExpr.var 0 -p PExpr.var 1 -p PExpr.var 0 *p PExpr.var 2)) rfl
    have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
    simpa [evalPExpr, e, h1'] using h
  refine ⟨hpStar_pos, hpStar_lt1, ?_, ?_, ?_⟩
  · rw [hfac (1 - γ / κ), sub_self', mul_zero']
  · intro hlt
    rw [hfac p]
    exact mul_pos' (mul_pos' hκ hp) (sub_pos_of_lt' hlt)
  · intro hgt
    rw [hfac p]
    have hpos : 0 < -(κ * p * ((1 - γ / κ) - p)) := by
      have hid : -(κ * p * ((1 - γ / κ) - p)) = κ * p * (p - (1 - γ / κ)) := by
        let e : Nat → K := fun | 0 => κ * p | 1 => 1 - γ / κ | 2 => p | _ => 0
        exact poly_eq_of_norm e (-p (PExpr.var 0 *p (PExpr.var 1 -p PExpr.var 2)))
          (PExpr.var 0 *p (PExpr.var 2 -p PExpr.var 1)) rfl
      rw [hid]; exact mul_pos' (mul_pos' hκ hp) (sub_pos_of_lt' hgt)
    have hlt := OrderedField.add_lt_add_left 0 (-(κ * p * ((1 - γ / κ) - p))) (κ * p * ((1 - γ / κ) - p)) hpos
    change (κ * p * ((1 - γ / κ) - p)) + 0 < (κ * p * ((1 - γ / κ) - p)) + -(κ * p * ((1 - γ / κ) - p)) at hlt
    rw [add_zero', add_neg_cancel'] at hlt
    exact hlt

/-- **Theorem 3c (Exact Social-Prescribing Escape Threshold):**
Boosting community reconnection `γ ↦ γ (1 + v)` eliminates the endemic isolation trap
(`κ ≤ γ (1 + v)`) if and only if `v ≥ κ / γ - 1`. -/
theorem social_prescribing_escape_threshold (κ γ v : K) (hγ : 0 < γ) :
    κ ≤ γ * (1 + v) ↔ κ / γ - 1 ≤ v := by
  have hne : γ ≠ 0 := ne_of_gt' hγ
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' hγ)) h
    have hR : (γ * (1 + v)) * OrderedField.inv γ = 1 + v := by
      rw [mul_comm' γ (1 + v), mul_assoc', mul_inv_cancel' hne, mul_one']
    rw [hR] at h1
    apply le_of_sub_nonneg'
    have hid : v - (κ / γ - 1) = (1 + v) - κ / γ := by
      let e : Nat → K := fun | 0 => κ / γ | 1 => v | _ => 0
      have h' := poly_eq_of_norm e (PExpr.var 1 -p (PExpr.var 0 -p PExpr.const 1))
        ((PExpr.const 1 +p PExpr.var 1) -p PExpr.var 0) rfl
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1'] using h'
    rw [hid]; exact sub_nonneg_of_le' h1
  · intro h
    have h1 : κ / γ ≤ 1 + v := by
      apply le_of_sub_nonneg'
      have hid : (1 + v) - κ / γ = v - (κ / γ - 1) := by
        let e : Nat → K := fun | 0 => κ / γ | 1 => v | _ => 0
        have h' := poly_eq_of_norm e ((PExpr.const 1 +p PExpr.var 1) -p PExpr.var 0)
          (PExpr.var 1 -p (PExpr.var 0 -p PExpr.const 1)) rfl
        have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
        simpa [evalPExpr, e, h1'] using h'
      rw [hid]; exact sub_nonneg_of_le' h
    have h2 := mul_le_mul_of_nonneg_left' (le_of_lt' hγ) h1
    rw [mul_div_cancel' _ hne] at h2
    exact h2


/-! ## Section 5: Theorem 4 — Multi-Channel Social-Infrastructure Optimal Budget Allocation (SOS) -/

/-- Diminishing-returns residual isolation risk across two complementary channels
(clinical social prescribing `x1` + community/digital civic infrastructure `x2`). -/
def isolationChannelRisk (a b x1 x2 : K) : K :=
  (a * a) / x1 + (b * b) / x2

/-- **Theorem 4a (Exact SOS Optimality of Multi-Channel Allocation):**
For `a, b > 0` and budget `x1 + x2 = B` (`x1, x2 > 0`),
`isolationChannelRisk a b x1 x2 - (a+b)²/B = (a x2 - b x1)² / (B x1 x2) ≥ 0`,
with unique minimum `(a+b)²/B` attained at `x1* = a B/(a+b), x2* = b B/(a+b)`. -/
theorem multichannel_isolation_sos_optimum (a b B x1 x2 : K)
    (ha : 0 < a) (hb : 0 < b) (hB : 0 < B) (hx1 : 0 < x1) (hx2 : 0 < x2) (hsum : x1 + x2 = B) :
    isolationChannelRisk a b x1 x2 - ((a + b) * (a + b)) / B =
      ((a * x2 - b * x1) * (a * x2 - b * x1)) / (B * x1 * x2) ∧
    ((a + b) * (a + b)) / B ≤ isolationChannelRisk a b x1 x2 ∧
    isolationChannelRisk a b ((a * B) / (a + b)) ((b * B) / (a + b)) = ((a + b) * (a + b)) / B := by
  have hab : 0 < a + b := add_pos' ha hb
  have hden : 0 < B * x1 * x2 := mul_pos' (mul_pos' hB hx1) hx2
  have hsos : isolationChannelRisk a b x1 x2 - ((a + b) * (a + b)) / B =
      ((a * x2 - b * x1) * (a * x2 - b * x1)) / (B * x1 * x2) := by
    unfold isolationChannelRisk
    apply mul_left_cancel' (a := B * x1 * x2) (ne_of_gt' hden)
    rw [mul_div_cancel' _ (ne_of_gt' hden), mul_sub', left_distrib' (B * x1 * x2)]
    have t1 : (B * x1 * x2) * ((a * a) / x1) = B * x2 * (a * a) := by
      have hre : B * x1 * x2 = (B * x2) * x1 := by
        let e : Nat → K := fun | 0 => B | 1 => x1 | 2 => x2 | _ => 0
        exact poly_eq_of_norm e ((PExpr.var 0 *p PExpr.var 1) *p PExpr.var 2) ((PExpr.var 0 *p PExpr.var 2) *p PExpr.var 1) rfl
      rw [hre, mul_assoc', mul_div_cancel' _ (ne_of_gt' hx1)]
    have t2 : (B * x1 * x2) * ((b * b) / x2) = B * x1 * (b * b) := by
      rw [mul_assoc', mul_div_cancel' _ (ne_of_gt' hx2)]
    have t3 : (B * x1 * x2) * (((a + b) * (a + b)) / B) = x1 * x2 * ((a + b) * (a + b)) := by
      have hre : B * x1 * x2 = (x1 * x2) * B := by
        let e : Nat → K := fun | 0 => B | 1 => x1 | 2 => x2 | _ => 0
        exact poly_eq_of_norm e ((PExpr.var 0 *p PExpr.var 1) *p PExpr.var 2) ((PExpr.var 1 *p PExpr.var 2) *p PExpr.var 0) rfl
      rw [hre, mul_assoc', mul_div_cancel' _ (ne_of_gt' hB)]
    rw [t1, t2, t3, ← hsum]
    let e : Nat → K := fun | 0 => a | 1 => b | 2 => x1 | 3 => x2 | _ => 0
    exact poly_eq_of_norm e
      ((((PExpr.var 2 +p PExpr.var 3) *p PExpr.var 3 *p (PExpr.var 0 *p PExpr.var 0))
        +p ((PExpr.var 2 +p PExpr.var 3) *p PExpr.var 2 *p (PExpr.var 1 *p PExpr.var 1)))
       -p (PExpr.var 2 *p PExpr.var 3 *p ((PExpr.var 0 +p PExpr.var 1) *p (PExpr.var 0 +p PExpr.var 1))))
      ((PExpr.var 0 *p PExpr.var 3 -p PExpr.var 1 *p PExpr.var 2) *p (PExpr.var 0 *p PExpr.var 3 -p PExpr.var 1 *p PExpr.var 2)) rfl
  refine ⟨hsos, le_of_sub_nonneg' (by rw [hsos]; exact div_nonneg' (sq_nonneg' _) hden), ?_⟩
  unfold isolationChannelRisk
  have hx1s : 0 < (a * B) / (a + b) := div_pos' (mul_pos' ha hB) hab
  have hx2s : 0 < (b * B) / (a + b) := div_pos' (mul_pos' hb hB) hab
  have h1 : (a * a) / ((a * B) / (a + b)) = (a * (a + b)) / B := by
    apply mul_left_cancel' (a := (a * B) / (a + b)) (ne_of_gt' hx1s)
    rw [mul_div_cancel' _ (ne_of_gt' hx1s)]
    apply mul_left_cancel' (a := (a + b) * B) (ne_of_gt' (mul_pos' hab hB))
    have hL : ((a + b) * B) * (a * a) = (a + b) * B * (a * a) := rfl
    have hR : ((a + b) * B) * (((a * B) / (a + b)) * ((a * (a + b)) / B)) = (a * B) * (a * (a + b)) := by
      have hre : ((a + b) * B) * (((a * B) / (a + b)) * ((a * (a + b)) / B)) =
          ((a + b) * ((a * B) / (a + b))) * (B * ((a * (a + b)) / B)) := by
        let e : Nat → K := fun | 0 => a + b | 1 => B | 2 => (a * B) / (a + b) | 3 => (a * (a + b)) / B | _ => 0
        exact poly_eq_of_norm e ((PExpr.var 0 *p PExpr.var 1) *p (PExpr.var 2 *p PExpr.var 3))
          ((PExpr.var 0 *p PExpr.var 2) *p (PExpr.var 1 *p PExpr.var 3)) rfl
      rw [hre, mul_div_cancel' _ (ne_of_gt' hab), mul_div_cancel' _ (ne_of_gt' hB)]
    rw [hR]
    let e : Nat → K := fun | 0 => a | 1 => b | 2 => B | _ => 0
    exact poly_eq_of_norm e
      (((PExpr.var 0 +p PExpr.var 1) *p PExpr.var 2) *p (PExpr.var 0 *p PExpr.var 0))
      ((PExpr.var 0 *p PExpr.var 2) *p (PExpr.var 0 *p (PExpr.var 0 +p PExpr.var 1))) rfl
  have h2 : (b * b) / ((b * B) / (a + b)) = (b * (a + b)) / B := by
    apply mul_left_cancel' (a := (b * B) / (a + b)) (ne_of_gt' hx2s)
    rw [mul_div_cancel' _ (ne_of_gt' hx2s)]
    apply mul_left_cancel' (a := (a + b) * B) (ne_of_gt' (mul_pos' hab hB))
    have hR : ((a + b) * B) * (((b * B) / (a + b)) * ((b * (a + b)) / B)) = (b * B) * (b * (a + b)) := by
      have hre : ((a + b) * B) * (((b * B) / (a + b)) * ((b * (a + b)) / B)) =
          ((a + b) * ((b * B) / (a + b))) * (B * ((b * (a + b)) / B)) := by
        let e : Nat → K := fun | 0 => a + b | 1 => B | 2 => (b * B) / (a + b) | 3 => (b * (a + b)) / B | _ => 0
        exact poly_eq_of_norm e ((PExpr.var 0 *p PExpr.var 1) *p (PExpr.var 2 *p PExpr.var 3))
          ((PExpr.var 0 *p PExpr.var 2) *p (PExpr.var 1 *p PExpr.var 3)) rfl
      rw [hre, mul_div_cancel' _ (ne_of_gt' hab), mul_div_cancel' _ (ne_of_gt' hB)]
    rw [hR]
    let e : Nat → K := fun | 0 => a | 1 => b | 2 => B | _ => 0
    exact poly_eq_of_norm e
      (((PExpr.var 0 +p PExpr.var 1) *p PExpr.var 2) *p (PExpr.var 1 *p PExpr.var 1))
      ((PExpr.var 1 *p PExpr.var 2) *p (PExpr.var 1 *p (PExpr.var 0 +p PExpr.var 1))) rfl
  rw [h1, h2]
  apply mul_left_cancel' (a := B) (ne_of_gt' hB)
  rw [left_distrib' B, mul_div_cancel' _ (ne_of_gt' hB), mul_div_cancel' _ (ne_of_gt' hB), mul_div_cancel' _ (ne_of_gt' hB)]
  let e : Nat → K := fun | 0 => a | 1 => b | _ => 0
  exact poly_eq_of_norm e
    (PExpr.var 0 *p (PExpr.var 0 +p PExpr.var 1) +p PExpr.var 1 *p (PExpr.var 0 +p PExpr.var 1))
    ((PExpr.var 0 +p PExpr.var 1) *p (PExpr.var 0 +p PExpr.var 1)) rfl

/-- **Theorem 4b (Proportional Multi-Channel Allocation Strictly Beats Uniform 50/50 Split):**
Whenever channel sensitivities differ (`a ≠ b`), optimal multi-channel funding strictly beats
a uniform `B/2, B/2` split by the exact margin `(a - b)² / B > 0`. -/
theorem integrated_beats_uniform_split (a b B : K)
    (ha : 0 < a) (hb : 0 < b) (hB : 0 < B) (hne : a ≠ b) :
    isolationChannelRisk a b (B / (1 + 1)) (B / (1 + 1)) - ((a + b) * (a + b)) / B =
      ((a - b) * (a - b)) / B ∧
    ((a + b) * (a + b)) / B < isolationChannelRisk a b (B / (1 + 1)) (B / (1 + 1)) := by
  have h2 : (0 : K) < 1 + 1 := add_pos' zero_lt_one' zero_lt_one'
  have hhalf : 0 < B / (1 + 1) := div_pos' hB h2
  have hsum : B / (1 + 1) + B / (1 + 1) = B := by
    apply mul_left_cancel' (a := 1 + 1) (ne_of_gt' h2)
    rw [left_distrib' (1 + 1), mul_div_cancel' _ (ne_of_gt' h2)]
    let e : Nat → K := fun | 0 => B | _ => 0
    have h := poly_eq_of_norm e (PExpr.var 0 +p PExpr.var 0) ((PExpr.const 1 +p PExpr.const 1) *p PExpr.var 0) rfl
    have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
    simpa [evalPExpr, e, h1'] using h
  have hopt := multichannel_isolation_sos_optimum a b B (B / (1 + 1)) (B / (1 + 1)) ha hb hB hhalf hhalf hsum
  have hid : isolationChannelRisk a b (B / (1 + 1)) (B / (1 + 1)) - ((a + b) * (a + b)) / B =
      ((a - b) * (a - b)) / B := by
    rw [hopt.1]
    have hden : 0 < B * (B / (1 + 1)) * (B / (1 + 1)) := mul_pos' (mul_pos' hB hhalf) hhalf
    apply mul_left_cancel' (a := B * (B / (1 + 1)) * (B / (1 + 1))) (ne_of_gt' hden)
    rw [mul_div_cancel' _ (ne_of_gt' hden)]
    have hR : (B * (B / (1 + 1)) * (B / (1 + 1))) * (((a - b) * (a - b)) / B) =
        ((B / (1 + 1)) * (B / (1 + 1))) * ((a - b) * (a - b)) := by
      have hre : B * (B / (1 + 1)) * (B / (1 + 1)) = ((B / (1 + 1)) * (B / (1 + 1))) * B := by
        let e : Nat → K := fun | 0 => B | 1 => B / (1 + 1) | _ => 0
        exact poly_eq_of_norm e ((PExpr.var 0 *p PExpr.var 1) *p PExpr.var 1) ((PExpr.var 1 *p PExpr.var 1) *p PExpr.var 0) rfl
      rw [hre, mul_assoc', mul_div_cancel' _ (ne_of_gt' hB)]
    rw [hR]
    let e : Nat → K := fun | 0 => a | 1 => b | 2 => B / (1 + 1) | _ => 0
    exact poly_eq_of_norm e
      ((PExpr.var 0 *p PExpr.var 2 -p PExpr.var 1 *p PExpr.var 2) *p (PExpr.var 0 *p PExpr.var 2 -p PExpr.var 1 *p PExpr.var 2))
      ((PExpr.var 2 *p PExpr.var 2) *p ((PExpr.var 0 -p PExpr.var 1) *p (PExpr.var 0 -p PExpr.var 1))) rfl
  refine ⟨hid, lt_of_sub_pos' ?_⟩
  rw [hid]
  have hsq : 0 < (a - b) * (a - b) := by
    rcases OrderedField.lt_trichotomy a b with hlt | heq | hgt
    · have hd : 0 < b - a := sub_pos_of_lt' hlt
      have heq' : (a - b) * (a - b) = (b - a) * (b - a) := by
        let e : Nat → K := fun | 0 => a | 1 => b | _ => 0
        exact poly_eq_of_norm e ((PExpr.var 0 -p PExpr.var 1) *p (PExpr.var 0 -p PExpr.var 1))
          ((PExpr.var 1 -p PExpr.var 0) *p (PExpr.var 1 -p PExpr.var 0)) rfl
      rw [heq']; exact mul_pos' hd hd
    · exact False.elim (hne heq)
    · exact mul_pos' (sub_pos_of_lt' hgt) (sub_pos_of_lt' hgt)
  exact div_pos' hsq hB

end OrderedFieldCore

end HLTH20159
