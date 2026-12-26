import Wetgeving.Rijk.Omgevingswet.H10.Gedoogplichten
import Wetgeving.Rijk.WetEconomischeDelicten.H02.Straffen

/-!
# Samenhang: de gedoogplichten van de Omgevingswet

Wie een gedoogplicht van de Omgevingswet niet nakomt, krijgt volgens art. 6 lid 3 een lichte straf. Op 1 januari 2026 verviel art. 10.20 Omgevingswet;
art. 10.10j kwam ervoor in de plaats. Art. 1a is toen aangepast, art. 6 lid 3 niet.
-/

namespace Wetgeving.WetEconomischeDelicten

open Omgevingswet (Art10_2_Feiten Ontwerponderzoek art10_2_gedoogplicht art10_10j_gedoogplicht)

/-- Een gedoogplicht van hoofdstuk 10 Omgevingswet als voorschrift. -/
def gedoogvoorschrift (artikel : Nummer) : Voorschrift := { wet := .omgevingswet, artikel }

/-- De hoogste straf voor wie geen onderzoek voor een ontwerp toelaat: volgens art. 10.2 bij een weg of waterstaatswerk, volgens art. 10.10j bij een
ander werk. -/
def weigering_ontwerp : Art10_2_Feiten ⊕ Ontwerponderzoek → Option Strafmaximum
  | .inl f => if art10_2_gedoogplicht f then art6_maximum (gedoogvoorschrift nr!"10.2") true false false else none
  | .inr o => if art10_10j_gedoogplicht o then art6_maximum (gedoogvoorschrift nr!"10.10j") true false false else none

/-- **De lichte straf verwijst naar een vervallen artikel.** Art. 6 lid 3 noemt nog art. 10.20, dat art. 1a niet meer noemt, en niet art. 10.10j. -/
theorem art6_lid3_oudNummer :
    art6_lid3_geldt (gedoogvoorschrift nr!"10.20") = true ∧ (gedoogvoorschrift nr!"10.20").vindplaatsen = [] ∧
    art6_lid3_geldt (gedoogvoorschrift nr!"10.10j") = false ∧
    (gedoogvoorschrift nr!"10.10j").categorieen = [.art1a .onder3] := by decide +kernel

/-- **Hetzelfde meetwerk weigeren wordt bij een spoorlijn zwaarder bestraft dan bij een weg.** Voor een weg is het maximum twee maanden hechtenis of een
boete van de eerste categorie, voor een werk van art. 10.13–10.15 een half jaar of de vierde categorie. -/
theorem weigering_ontwerp_ongelijk (f : Art10_2_Feiten) (o : Ontwerponderzoek) (hf : art10_2_gedoogplicht f = true)
    (ho : art10_10j_gedoogplicht o = true) :
    weigering_ontwerp (.inl f) = some ⟨.hechtenis, 2, .eerste⟩ ∧ weigering_ontwerp (.inr o) = some ⟨.hechtenis, 6, .vierde⟩ := by
  simp only [weigering_ontwerp, hf, ho, ite_true]
  decide +kernel

/-- Bijkomende straffen en maatregelen kunnen daardoor bij art. 10.10j wel en bij art. 10.2 niet (art. 6 lid 2 en 3). -/
theorem weigering_ontwerp_bijkomend :
    art6_lid2_bijkomendMogelijk (gedoogvoorschrift nr!"10.10j") = true ∧
      art6_lid2_bijkomendMogelijk (gedoogvoorschrift nr!"10.2") = false := by decide +kernel

end Wetgeving.WetEconomischeDelicten
