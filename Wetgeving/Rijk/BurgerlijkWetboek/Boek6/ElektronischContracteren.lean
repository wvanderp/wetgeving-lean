import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.ElektronischVerkeer
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.AlgemeneVoorwaarden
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

/-- Art. 6:227b lid 1 en 2: wat de elektronische dienstverlener op een bepaald moment heeft
verstrekt: informatie over stappen, archivering, foutherstel, talen en gedragscodes, en de
voorwaarden van de overeenkomst die geen algemene voorwaarden zijn, beschikbaar voor latere
kennisname. De vijf informatievelden geven aan dat de informatie duidelijk, begrijpelijk en
ondubbelzinnig was. Voor de plicht van lid 1 en voor lid 4 telt de stand voordat de overeenkomst
tot stand kwam, voor lid 5 die van nu. -/
@[artikel "6:227b" 1, artikel "6:227b" 2]
structure InformatieElektronischeOvereenkomst where
  stappen : Bool
  archiveringEnToegang : Bool
  foutenHerkennenEnHerstellen : Bool
  talen : Bool
  gedragscodes : Bool
  /-- Lid 2: zie `art6_227b_lid2_opTeSlaan`. Voor algemene voorwaarden geldt dit lid niet. -/
  bijzondereVoorwaardenOpslaan : Bool
  deriving DecidableEq, Repr

/-- Art. 6:227b lid 2: kan de wederpartij alle voorwaarden opslaan waarvoor dat moet? "niet zijnde algemene voorwaarden als bedoeld in artikel 231"; daarvoor geldt art. 6:234. Bij elk beding: of het kan worden opgeslagen. -/
@[artikel "6:227b" 2]
def art6_227b_lid2_opTeSlaan (bedingen : List (Voorwaardenbeding × Bool)) : Bool :=
  bedingen.all fun (b, opTeSlaan) => art6_231_a_algemeneVoorwaarde b || opTeSlaan

/-- Art. 6:227b lid 1: is de dienstverlener zijn plicht nagekomen om vooraf over alle vijf onderdelen te informeren? `i`: de stand voordat de overeenkomst tot stand kwam. -/
@[artikel "6:227b" 1]
def InformatieElektronischeOvereenkomst.lid1Nagekomen (i : InformatieElektronischeOvereenkomst) (lid1Geldt : Bool) : Bool :=
  !lid1Geldt || (i.stappen && i.archiveringEnToegang && i.foutenHerkennenEnHerstellen && i.talen && i.gedragscodes)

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

/-- **Wie vooraf alles uitlegt, loopt volgens dit artikel geen risico op vernietiging of ontbinding.** Art. 6:227c staat daar los van. Komt de informatie over het archief pas na de bestelling, dan is de plicht geschonden, maar kan de klant vanaf dat moment niet meer
ontbinden. Dat er algemene voorwaarden bij zijn die hij niet kan opslaan, telt hier niet; bij een eigen afspraak wel. -/
theorem art6_227b_nagekomen (i : InformatieElektronischeOvereenkomst) (dienst : Dienst) (g b w : Bool) (h : i.lid1Nagekomen g = true) (h2 : i.bijzondereVoorwaardenOpslaan = true) :
    i.geldigheid g b w = .geldig ∧ i.magOntbinden dienst g = false ∧
    (let vooraf : InformatieElektronischeOvereenkomst := ⟨true, false, true, true, true, true⟩; let nu := { vooraf with archiveringEnToegang := true }; let webwinkel : Dienst := ⟨true, true, true, true⟩
      vooraf.lid1Nagekomen true = false ∧ vooraf.magOntbinden webwinkel true = true ∧ nu.magOntbinden webwinkel true = false) ∧
    [InformatieElektronischeOvereenkomst.mk false true true true true true, ⟨true, true, false, true, true, true⟩, ⟨true, true, true, false, true, true⟩, ⟨true, true, true, true, false, true⟩].map (·.lid1Nagekomen true) = [false, false, false, false] ∧
    art6_227b_lid2_opTeSlaan [(⟨true, false, true⟩, false)] = true ∧ art6_227b_lid2_opTeSlaan [(⟨true, false, true⟩, false), (⟨false, false, true⟩, false)] = false ∧ art6_227b_lid2_opTeSlaan [(⟨false, false, true⟩, true)] = true := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide⟩ <;>
    obtain ⟨s, a, f, t, c, v⟩ := i <;> cases g <;> simp_all [InformatieElektronischeOvereenkomst.lid1Nagekomen, InformatieElektronischeOvereenkomst.geldigheid, InformatieElektronischeOvereenkomst.magOntbinden]

/-- **Alleen bedrijven onderling kunnen de informatieplicht van lid 1 wegcontracteren** (lid 6). Een beding in een overeenkomst met een consument helpt niet, en zonder beding geldt zij ook tussen bedrijven.
Geldt lid 1 niet, dan is er ook niets geschonden. -/
theorem art6_227b_lid6_afwijken (i : InformatieElektronischeOvereenkomst) : let dienst : Dienst := ⟨true, true, true, true⟩
    dienst.art6_227b_lid1Geldt false false true = true ∧ dienst.art6_227b_lid1Geldt false true false = true ∧ dienst.art6_227b_lid1Geldt false true true = false ∧
    ({ dienst with geheelElektronisch := false } : Dienst).art6_227b_lid1Geldt false false false = false ∧ i.lid1Nagekomen (dienst.art6_227b_lid1Geldt false true true) = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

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
zodra ze voor de geadresseerde toegankelijk zijn. Is dat op dag `op` zo? -/
@[artikel "6:227c" 3]
def art6_227c_ontvangen (toegankelijkOp : Option Dag) (op : Dag) : Bool := toegankelijkOp.any (· ≤ op)

/-- De elektronische bevestiging dat een verklaring is ontvangen (art. 6:227c lid 2). -/
@[artikel "6:227c" 2, artikel "6:227c" 3]
structure Ontvangstbevestiging where
  /-- De dag waarop zij voor de wederpartij toegankelijk werd; `none` zolang zij er niet is. -/
  toegankelijkOp : Option Dag := none
  /-- De laatste dag waarop bevestigen nog "zo spoedig mogelijk" was (oordeel). -/
  uiterlijk : Dag
  deriving DecidableEq, Repr

/-- Art. 6:227c lid 2, eerste en derde zin: staat op dag `op` vast dat niet tijdig is bevestigd? Dan is de plicht om "zo spoedig mogelijk langs elektronische weg" te bevestigen geschonden, ook als er later nog een bevestiging komt.
Leeskeuze: "tijdig" is hetzelfde als "zo spoedig mogelijk". -/
@[artikel "6:227c" 2]
def Ontvangstbevestiging.nietTijdig (b : Ontvangstbevestiging) (op : Dag) : Bool := decide (b.uiterlijk < op) && !art6_227c_ontvangen b.toegankelijkOp b.uiterlijk

/-- Art. 6:227c lid 1, 2, 4–6: het ontbreken van toegankelijke middelen voor
foutherstel kan vernietigbaarheid opleveren, met een vermoeden van invloed.
Een elektronisch aanbod geldt als verworpen als het niet tijdig is bevestigd, ook als
er later alsnog een bevestiging komt. Een aanvaarder kan ontbinden zolang bevestiging
ontbreekt. De laatste twee resultaten geven die respectieve gevolgen op dag `op` aan. -/
@[artikel "6:227c" 1, artikel "6:227c" 2, artikel "6:227c" 4, artikel "6:227c" 5, artikel "6:227c" 6]
def Dienst.art6_227c_gevolgen (dienst : Dienst) (verklaring : ElektronischeVerklaring)
    (uitsluitendIndividueleCommunicatie beideHandelenZakelijk afwijkingBedongen
      foutherstelMogelijk invloedBewezen vermoedenWeerlegd : Bool) (verklaringToegankelijkOp : Option Dag)
    (bevestiging : Ontvangstbevestiging) (op : Dag) : Geldigheid × Bool × Bool :=
  let geldt := dienst.informatiemaatschappij && !uitsluitendIndividueleCommunicatie &&
    !(beideHandelenZakelijk && afwijkingBedongen)
  let gebrek := geldt && !foutherstelMogelijk && (invloedBewezen || !vermoedenWeerlegd)
  let ontvangen := geldt && art6_227c_ontvangen verklaringToegankelijkOp op
  let g := if gebrek then Geldigheid.vernietigbaar else .geldig
  match verklaring with
  | .aanvaarding => (g, false, ontvangen && !art6_227c_ontvangen bevestiging.toegankelijkOp op)
  | .aanbodOpUitnodiging => (g, ontvangen && bevestiging.nietTijdig op, false)

/-- Uitblijven van bevestiging kan een elektronisch aanbod doen vervallen
als verworpen. Bij aanvaarding geeft hetzelfde verzuim het recht te ontbinden
zolang de bevestiging ontbreekt. -/
theorem art6_227c_aanbodEnAanvaarding :
    let dienst : Dienst := ⟨true, true, true, true⟩
    let geen : Ontvangstbevestiging := { uiterlijk := 11 }; let opTijd : Ontvangstbevestiging := { toegankelijkOp := some 11, uiterlijk := 11 }
    dienst.art6_227c_gevolgen .aanbodOpUitnodiging false false false true false false (some 10) geen 12 = (.geldig, true, false) ∧
    dienst.art6_227c_gevolgen .aanvaarding false false false true false false (some 10) geen 12 = (.geldig, false, true) ∧
    dienst.art6_227c_gevolgen .aanvaarding false false false false false false (some 10) opTijd 12 = (.vernietigbaar, false, false) ∧
    dienst.art6_227c_gevolgen .aanvaarding true false false false false false (some 10) geen 12 = (.geldig, false, false) := by decide

/-- **Met een consument kan van dit artikel niet worden afgeweken** (lid 6): zijn bestelling blijft vernietigbaar als hij fouten niet kon herstellen, en hij kan ontbinden zolang de bevestiging uitblijft.
Tussen bedrijven kan het wel, maar alleen met een beding. Weerlegt de winkel het vermoeden dat het gebrek invloed had (lid 5), dan blijft de overeenkomst geldig, tenzij die invloed is bewezen. -/
theorem art6_227c_lid5_en_6 :
    let dienst : Dienst := ⟨true, true, true, true⟩
    let gevolgen (zakelijk beding bewezen weerlegd : Bool) := dienst.art6_227c_gevolgen .aanvaarding false zakelijk beding false bewezen weerlegd (some 10) { uiterlijk := 11 } 12
    gevolgen false true false false = (.vernietigbaar, false, true) ∧ gevolgen true false false false = (.vernietigbaar, false, true) ∧ gevolgen true true false false = (.geldig, false, false) ∧
    gevolgen false false false true = (.geldig, false, true) ∧ gevolgen false false true true = (.vernietigbaar, false, true) := by decide

/-- **Een te late bevestiging redt een aanbod niet meer, maar maakt wel een eind aan het recht om te ontbinden** (lid 2). Een klant bestelt op dag 10 op uitnodiging van een webwinkel en krijgt pas op dag 15 bericht, terwijl dat op dag 11 had gemoeten:
zijn aanbod geldt als verworpen, ook na dag 15. Aanvaardde hij een aanbod van de winkel, dan kon hij tot dag 15 ontbinden. Op dag 11 is er nog niets te laat, en met een bevestiging op dag 11 blijft het aanbod staan. -/
theorem art6_227c_teLaatBevestigd :
    let dienst : Dienst := ⟨true, true, true, true⟩
    let gevolg (v : ElektronischeVerklaring) (bevestigd : Option Dag) (op : Dag) := (dienst.art6_227c_gevolgen v false false false true false false (some 10) { toegankelijkOp := bevestigd, uiterlijk := 11 } op).2
    gevolg .aanbodOpUitnodiging (some 15) 16 = (true, false) ∧ gevolg .aanbodOpUitnodiging (some 15) 11 = (false, false) ∧ gevolg .aanbodOpUitnodiging (some 11) 16 = (false, false) ∧
    gevolg .aanvaarding (some 15) 14 = (false, true) ∧ gevolg .aanvaarding (some 15) 15 = (false, false) ∧ gevolg .aanvaarding none 9 = (false, false) ∧ gevolg .aanvaarding none 10 = (false, true) := by decide

end Wetgeving.BurgerlijkWetboek
