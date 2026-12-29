import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Vereniging

/-!
# Burgerlijk Wetboek Boek 2: de algemene vergadering en wijziging van de statuten

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 2:39 lid 1: de statuten kunnen een afgevaardigdenvergadering instellen.
De afgevaardigden komen uit de leden en ieder lid moet aan de verkiezing kunnen
deelnemen. Op voordracht en drempels werken de regels van art. 2:37 door. -/
@[artikel "2:39" 1]
def art2_39_afgevaardigden (statutenRegelenWijzeEnAantal doorEnUitLeden deelnameElkLid : Bool)
    (drempels : Option (Nat × Nat × Nat × Nat)) : Bool :=
  statutenRegelenWijzeEnAantal && doorEnUitLeden && deelnameElkLid &&
    drempels.all (fun (voorstellen, kiezers, stemmen, uitgebracht) => art2_37_drempels voorstellen kiezers stemmen uitgebracht)

/-- Art. 2:39 lid 2: een statutair referendum schorst de uitvoering van het
betrokken besluit zolang de uitslag niet vaststaat. -/
@[artikel "2:39" 2]
def art2_39_uitvoeringGeschorst (statutenSchrijvenReferendumVoor uitslagBekend : Bool) : Bool :=
  statutenSchrijvenReferendumVoor && !uitslagBekend

/-- Art. 2:40: de restbevoegdheid ligt bij de algemene vergadering. Met
voorkennis van het bestuur kan een unaniem besluit van alle leden of
afgevaardigden ook buiten de vergadering haar kracht hebben. -/
@[artikel "2:40" 1, artikel "2:40" 2]
def art2_40_bevoegdheidEnBesluit (opgedragenAanAnder alleLedenOfAfgevaardigdenStemmenIn voorkennisBestuur : Bool) : Bool × Bool :=
  (!opgedragenAanAnder, alleLedenOfAfgevaardigdenStemmenIn && voorkennisBestuur)

/-- Een te hoge statutaire voordrachtsdrempel geldt ook niet voor afgevaardigden.
Een referendum schorst de uitvoering, en voor een besluit buiten de vergadering
is alleen unanimiteit onvoldoende zonder voorkennis van het bestuur. -/
theorem art2_39_en_40_referendum :
    art2_39_afgevaardigden true true true (some (2, 10, 6, 9)) = true ∧
    art2_39_afgevaardigden true true true (some (3, 10, 6, 9)) = false ∧
    art2_39_uitvoeringGeschorst true false = true ∧
    art2_39_uitvoeringGeschorst true true = false ∧
    art2_40_bevoegdheidEnBesluit false true false = (true, false) ∧
    art2_40_bevoegdheidEnBesluit true true true = (false, true) := by decide

/-- Art. 2:41 lid 1: het bestuur roept bijeen als het dat wenselijk vindt of de
wet of statuten het verlangen. De statuten kunnen ook anderen bevoegd maken. -/
@[artikel "2:41" 1]
def art2_41_gewoneOproep (isBestuur wenselijk wetOfStatutenVerplichten anderStatutairBevoegd : Bool) : Bool :=
  (isBestuur && (wenselijk || wetOfStatutenVerplichten)) || anderStatutairBevoegd

/-- Art. 2:41 lid 2–4: het schriftelijke verzoek van ten minste een tiende van
de stemmen of de kleinere statutaire drempel verplicht tot vergadering binnen
vier weken. Bij uitblijven van gevolg binnen veertien dagen kunnen verzoekers
onder de wettelijke voorwaarden zelf bijeenroepen. -/
@[artikel "2:41" 2, artikel "2:41" 3, artikel "2:41" 4]
def art2_41_verzoek (verzoekOp vandaag : Dag) (stemmenVerzoekers alleStemmen : Nat)
    (lagereDrempel : Option Nat) (schriftelijk elektronisch statutenSluitenElektronischUit
      tijdigGevolg statutenRegelenAndereOproep : Bool) : Option Dag × Bool :=
  let minimum := min ((alleStemmen + 9) / 10) (lagereDrempel.getD alleStemmen)
  let verzoekGeldig := (schriftelijk || (elektronisch && !statutenSluitenElektronischUit)) &&
    decide (0 < stemmenVerzoekers ∧ minimum ≤ stemmenVerzoekers)
  let einddag := AlgemeneTermijnenwet.einddag verzoekOp (.weken 4)
  let reactiedag := AlgemeneTermijnenwet.einddag verzoekOp (.dagen 14)
  (if verzoekGeldig then einddag else none,
    verzoekGeldig && !tijdigGevolg && !statutenRegelenAndereOproep && reactiedag.any (· < vandaag))

/-- Art. 2:41 lid 5: elektronische oproeping vergt instemming en verzending van
een leesbaar en reproduceerbaar bericht naar het voor dat doel gemelde adres.
De statuten kunnen elektronische oproeping uitsluiten. -/
@[artikel "2:41" 5]
def art2_41_magElektronischOproepen (instemming leesbaar reproduceerbaar naarGemeldAdres statutenAnders : Bool) : Bool :=
  instemming && leesbaar && reproduceerbaar && naarGemeldAdres && !statutenAnders

/-- Tien van honderd stemmen volstaan voor het oproepverzoek. De verzoekers
mogen pas na de reactietermijn zelf oproepen. Losse verzending per mail
zonder instemming is geen geldige elektronische oproeping. -/
theorem art2_41_tienStemmen :
    let d := Datum.nr ⟨2026, 9, 1⟩
    art2_41_verzoek d (d + 14) 10 100 none false true false false false = (some (d + 28), false) ∧
    art2_41_verzoek d (d + 15) 10 100 none false true false false false = (some (d + 28), true) ∧
    art2_41_verzoek d (d + 15) 9 100 none false true false false false = (none, false) ∧
    art2_41_verzoek d (d + 15) 9 100 (some 8) true false false false false = (some (d + 28), true) ∧
    art2_41_gewoneOproep true false true false = true ∧
    art2_41_magElektronischOproepen false true true true false = false := by decide +kernel

/-- Art. 2:42: bij een statutenwijziging of ontbindingsvoorstel is de
oproepingstermijn zeven dagen, met vijf dagen inzage of veertien dagen kennis
voor afdelingen en afgevaardigden. Bij voltallige vertegenwoordiging en
unanimiteit kunnen deze oproep- en inzage-eisen worden overgeslagen. -/
@[artikel "2:42" 1, artikel "2:42" 2, artikel "2:42" 3, artikel "2:42" 4]
def art2_42_voorbereiding (voorstelVermeld helemaalVertegenwoordigd unaniem metAfdelingenOfAfgevaardigden
    afschriftLetterlijk inzageTotNaDag : Bool) (dagenOproep dagenInzageOfKennis : Nat) : Bool :=
  (helemaalVertegenwoordigd && unaniem) || (voorstelVermeld && decide (7 ≤ dagenOproep) &&
    if metAfdelingenOfAfgevaardigden then decide (14 ≤ dagenInzageOfKennis) && afschriftLetterlijk
    else afschriftLetterlijk && inzageTotNaDag && decide (5 ≤ dagenInzageOfKennis))

/-- Art. 2:43 lid 1–4: twee derde van de uitgebrachte stemmen volstaat behoudens
de statuten. Een uitsluiting van wijziging kan alleen met voltallige
vertegenwoordiging en eenstemmigheid worden doorbroken. Een beperking wordt
ook bij eigen wijziging gerespecteerd. -/
@[artikel "2:43" 1, artikel "2:43" 2, artikel "2:43" 3, artikel "2:43" 4]
def art2_43_besluit (voor uitgebracht : Nat) (voltallig uitgesloten beperkingNageleefd : Bool)
    (statutaireMeerheidVoldaan : Option Bool) : Bool :=
  beperkingNageleefd && decide (0 < uitgebracht) &&
    (if uitgesloten then voltallig && voor == uitgebracht
    else statutaireMeerheidVoldaan.getD (decide (2 * uitgebracht ≤ 3 * voor)))

/-- Art. 2:43 lid 5 en 6: bij volledige rechtsbevoegdheid treedt de
statutenwijziging na de notariële akte in werking. Bij volledige rechtsbevoegdheid
of bij eerder neergelegde statuten is neerlegging van de wijziging en de
gewijzigde statuten verplicht. -/
@[artikel "2:43" 5, artikel "2:43" 6]
def art2_43_werking (geldigBesluit volledigRechtsbevoegd akteOpgemaakt eerderStatutenNeergelegd : Bool) : Bool × Bool :=
  let werkt := geldigBesluit && (!volledigRechtsbevoegd || akteOpgemaakt)
  (werkt, werkt && (volledigRechtsbevoegd || eerderStatutenNeergelegd))

/-- De unanimiteitsuitzondering vereist dat alle leden vertegenwoordigd zijn.
Twee derde volstaat onder de gewone regel, maar bij volledige rechtsbevoegdheid
treedt de wijziging pas na de notariële akte in werking. -/
theorem art2_42_en_43_statutenwijziging :
    art2_42_voorbereiding false true true false false false 0 0 = true ∧
    art2_42_voorbereiding false false true false false false 0 0 = false ∧
    art2_42_voorbereiding true false false true true true 7 13 = false ∧
    art2_42_voorbereiding true false false true true true 7 14 = true ∧
    art2_43_besluit 6 9 true false true none = true ∧
    art2_43_besluit 6 9 true true true none = false ∧
    art2_43_werking (art2_43_besluit 6 9 true false true none) true false false = (false, false) ∧
    art2_43_werking true true true false = (true, true) := by decide

end Wetgeving.BurgerlijkWetboek
