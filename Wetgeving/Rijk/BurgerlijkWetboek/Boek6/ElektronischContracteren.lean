import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.ElektronischVerkeer
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.ElektronischeVorm
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen

/-!
# Burgerlijk Wetboek Boek 6: elektronisch sluiten van overeenkomsten

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 6:227a lid 2: de elektronische vorm vervangt de schriftelijke vorm
voor een overeenkomst alleen als de wet geen tussenkomst van een rechter,
overheidsorgaan of beroepsbeoefenaar met publieke taak voorschrijft. -/
@[artikel "6:227a" 1, artikel "6:227a" 2]
def ElektronischeVorm.volstaatVoorOvereenkomst (e : ElektronischeVorm) (publiekeTussenkomstVereist : Bool) : Bool :=
  e.alsSchriftelijk && !publiekeTussenkomstVereist

/-- Een elektronisch document kan alle vier vormeisen vervullen, terwijl
het voor een overeenkomst met verplichte publieke tussenkomst niet volstaat. -/
theorem art6_227a_publiekeTussenkomst :
    let e : ElektronischeVorm := ⟨true, true, true, true⟩
    e.alsSchriftelijk = true ∧ e.volstaatVoorOvereenkomst true = false ∧
    e.volstaatVoorOvereenkomst false = true := by decide

/-- Art. 6:227b lid 1 en 2: de elektronische dienstverlener verstrekt informatie
over stappen, archivering, foutherstel, talen en gedragscodes, en maakt de andere
contractvoorwaarden beschikbaar voor latere kennisname. De vijf informatievelden
geven aan dat de informatie duidelijk, begrijpelijk en ondubbelzinnig was. -/
@[artikel "6:227b" 1, artikel "6:227b" 2]
structure InformatieElektronischeOvereenkomst where
  stappen : Bool
  archiveringEnToegang : Bool
  foutenHerkennenEnHerstellen : Bool
  talen : Bool
  gedragscodes : Bool
  bijzondereVoorwaardenOpslaan : Bool

/-- Art. 6:227b lid 3 en 6: de algemene voorlichting van lid 1 geldt niet bij
uitsluitend individuele elektronische communicatie. Contractueel afwijken kan
alleen als beide partijen beroeps- of bedrijfsmatig handelen. -/
@[artikel "6:227b" 3, artikel "6:227b" 6]
def Dienst.art6_227b_lid1Geldt (dienst : Dienst)
    (uitsluitendIndividueleCommunicatie beideHandelenZakelijk afwijkingBedongen : Bool) : Bool :=
  dienst.informatiemaatschappij && !uitsluitendIndividueleCommunicatie &&
    !(beideHandelenZakelijk && afwijkingBedongen)

/-- Art. 6:227b lid 4: ontbrekende informatie over stappen, foutherstel of talen
kan vernietigbaarheid opleveren als het de overeenkomst heeft beïnvloed.
Ontbrekende informatie over stappen of foutherstel leidt tot een bewijsvermoeden. -/
@[artikel "6:227b" 4]
def InformatieElektronischeOvereenkomst.geldigheid (i : InformatieElektronischeOvereenkomst)
    (lid1Geldt invloedBewezen vermoedenWeerlegd : Bool) : Geldigheid :=
  let stappenOfHerstelOntbreekt := !i.stappen || !i.foutenHerkennenEnHerstellen
  let invloed := invloedBewezen || (stappenOfHerstelOntbreekt && !vermoedenWeerlegd)
  if lid1Geldt && (stappenOfHerstelOntbreekt || !i.talen) && invloed then .vernietigbaar else .geldig

/-- Art. 6:227b lid 5: de wederpartij kan ontbinden zolang informatie over
archivering of gedragscodes ontbreekt of de bijzondere voorwaarden niet
voor latere raadpleging kunnen worden opgeslagen. -/
@[artikel "6:227b" 5]
def InformatieElektronischeOvereenkomst.magOntbinden (i : InformatieElektronischeOvereenkomst)
    (dienst : Dienst) (lid1Geldt : Bool) : Bool :=
  dienst.informatiemaatschappij && (!i.bijzondereVoorwaardenOpslaan ||
    (lid1Geldt && (!i.archiveringEnToegang || !i.gedragscodes)))

/-- Bij individueel mailcontact vervalt de eis van lid 1, maar de andere
contractvoorwaarden moeten kunnen worden opgeslagen. Bij een webwinkel
kan het ontbreken van informatie over foutherstel vernietigbaarheid opleveren. -/
theorem art6_227b_webwinkelEnMail :
    let dienst : Dienst := ⟨true, true, true, true⟩
    let i : InformatieElektronischeOvereenkomst := ⟨true, true, false, true, true, false⟩
    i.geldigheid (dienst.art6_227b_lid1Geldt false false false) false false = .vernietigbaar ∧
    i.geldigheid (dienst.art6_227b_lid1Geldt false false false) false true = .geldig ∧
    i.geldigheid (dienst.art6_227b_lid1Geldt true false false) true false = .geldig ∧
    i.magOntbinden dienst (dienst.art6_227b_lid1Geldt true false false) = true ∧
    ({ i with bijzondereVoorwaardenOpslaan := true } : InformatieElektronischeOvereenkomst).magOntbinden dienst true = false := by decide

/-- Art. 6:227c lid 2: de dienstverlener moet een ontvangen aanvaarding
of een aanbod naar aanleiding van zijn elektronische uitnodiging bevestigen. -/
@[artikel "6:227c" 2]
inductive ElektronischeVerklaring where
  | aanvaarding | aanbodOpUitnodiging

/-- Art. 6:227c lid 3: de verklaring en de bevestiging gelden als ontvangen
zodra ze voor de geadresseerde toegankelijk zijn. -/
@[artikel "6:227c" 3]
def art6_227c_ontvangen (toegankelijk : Bool) : Bool := toegankelijk

/-- Art. 6:227c lid 1, 2, 4–6: het ontbreken van toegankelijke middelen voor
foutherstel kan vernietigbaarheid opleveren, met een vermoeden van invloed.
Een elektronisch aanbod geldt als verworpen na uitblijven van tijdige
bevestiging. Een aanvaarder kan ontbinden zolang bevestiging ontbreekt.
De laatste twee resultaten geven die respectieve gevolgen aan. -/
@[artikel "6:227c" 1, artikel "6:227c" 2, artikel "6:227c" 4, artikel "6:227c" 5, artikel "6:227c" 6]
def Dienst.art6_227c_gevolgen (dienst : Dienst) (verklaring : ElektronischeVerklaring)
    (uitsluitendIndividueleCommunicatie beideHandelenZakelijk afwijkingBedongen
      foutherstelMogelijk invloedBewezen vermoedenWeerlegd verklaringToegankelijk
      bevestigingToegankelijk bevestigingstermijnVerstreken : Bool) : Geldigheid × Bool × Bool :=
  let geldt := dienst.informatiemaatschappij && !uitsluitendIndividueleCommunicatie &&
    !(beideHandelenZakelijk && afwijkingBedongen)
  let gebrek := geldt && !foutherstelMogelijk && (invloedBewezen || !vermoedenWeerlegd)
  let ontvangstZonderBevestiging := geldt && art6_227c_ontvangen verklaringToegankelijk &&
    !art6_227c_ontvangen bevestigingToegankelijk
  let g := if gebrek then Geldigheid.vernietigbaar else .geldig
  match verklaring with
  | .aanvaarding => (g, false, ontvangstZonderBevestiging)
  | .aanbodOpUitnodiging => (g, ontvangstZonderBevestiging && bevestigingstermijnVerstreken, false)

/-- Uitblijven van bevestiging kan een elektronisch aanbod doen vervallen
als verworpen. Bij aanvaarding geeft hetzelfde verzuim het recht te ontbinden
zolang de bevestiging ontbreekt. -/
theorem art6_227c_aanbodEnAanvaarding :
    let dienst : Dienst := ⟨true, true, true, true⟩
    dienst.art6_227c_gevolgen .aanbodOpUitnodiging false false false true false false true false true = (.geldig, true, false) ∧
    dienst.art6_227c_gevolgen .aanvaarding false false false true false false true false true = (.geldig, false, true) ∧
    dienst.art6_227c_gevolgen .aanvaarding false false false false false false true true true = (.vernietigbaar, false, false) ∧
    dienst.art6_227c_gevolgen .aanvaarding true false false false false false true false true = (.geldig, false, false) := by decide

end Wetgeving.BurgerlijkWetboek
