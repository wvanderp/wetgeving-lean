import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H04a.Instemming

/-!
# Samenhang: nietigheid in art. 27 lid 5 en vernietiging in Boek 3 BW

Art. 27 lid 5 noemt een besluit zonder instemming "nietig", maar alleen als de ondernemingsraad daar op tijd een beroep op doet. Dat lijkt meer op vernietigbaarheid
(art. 3:49–3:52 BW). De termijn is wel veel korter: een maand tegen drie jaar.
-/

namespace Wetgeving.WetOpDeOndernemingsraden

open BurgerlijkWetboek (Geldigheid Vernietigingspoging Vernietigingsgrond)

/-- **"Nietig" betekent hier: vernietigbaar.** Zonder beroep geldt het besluit, met een tijdig beroep niet. Bij gewone nietigheid zou zwijgen geen verschil maken. -/
theorem nietigheid_alsVernietigbaar (b : Regelingsbesluit) (t : Instemmingstraject) (hb : b.instemmingNodig = true) (ht : t.gedekt = false) (n : Nietigheidsberoep)
    (hn : n.tijdig = true) : geldigheidBesluit b t none = .geldig ∧ geldigheidBesluit b t (some n) = .nietig := by
  refine ⟨raadZwijgt b t, ?_⟩
  simp [geldigheidBesluit, hb, ht, hn]

/-- **De ondernemingsraad heeft een maand, een gewone partij drie jaar.** Bij een besluit dat op 2 maart 2026 is meegedeeld, is de raad op 1 juni te laat. Wie op 2 maart een
gewone grond kreeg om te vernietigen, kan dat op 1 juni met een brief nog tot in 2029. -/
theorem maandTegenDrieJaar : let besluit := Datum.nr ⟨2026, 3, 2⟩; let juni := Datum.nr ⟨2026, 6, 1⟩
    (Nietigheidsberoep.mk juni true (some besluit) none).tijdig = false ∧
    Vernietigingspoging.slaagt { weg := .verklaring { partijen := true }, grond := .andere (some besluit), op := juni } = true := by decide +kernel

/-- **Een beroep moet op papier**, en ook dat wijkt af: vernietigen volgens art. 3:50 BW kan met elke verklaring aan alle partijen. -/
theorem beroep_schriftelijk (d e : Dag) : (Nietigheidsberoep.mk d false none (some e)).tijdig = false ∧
    Vernietigingspoging.slaagt { weg := .verklaring { partijen := true }, grond := .andere (some d), op := d } = Vernietigingspoging.slaagt { weg := .vordering { partijen := true }, grond := .andere (some d), op := d } := by
  simp [Nietigheidsberoep.tijdig, Vernietigingspoging.slaagt]; rfl

end Wetgeving.WetOpDeOndernemingsraden
