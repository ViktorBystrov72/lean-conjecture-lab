import ConjectureLab.ShiftedArraysTransfer
import ConjectureLab.ShiftedArraysSeries

open ConjectureLab.ShiftedArraysTable

-- Transport the published order-six theorem to the general count.
example (n : ℕ) :
    count (n + 6) 3 + 2 * count (n + 3) 3 + 5 * count (n + 2) 3 =
      4 * count (n + 5) 3 + count n 3 := by
  simpa only [column_three] using ConjectureLab.ShiftedArrays.recurrence n

#print axioms valid_iff
#print axioms column_three
#print axioms inclusion_exclusion
#print axioms count_eq_row
#print axioms row_monic_degree
#print axioms row_of_certificate
#print axioms state_count
#print axioms count_eq_transfer
#print axioms recurrence_of_certificate
#print axioms characteristic_recurrence
