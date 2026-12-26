import Basis.Kalender
import Basis.Verwijzing
import Wetgeving.Europa.VerordeningOnlineTussenhandel.H01.Rechtsvordering

/-!
# Burgerlijk Wetboek Boek 3, titel 11: de collectieve actie (art. 3:305a–3:305e)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

`Eiserorganisatie.ontvankelijk` geeft de eisen van art. 3:305a met het lichtere regime van lid 6. De eisen gelden in deze vorm sinds 25 juni 2023, toen Richtlijn (EU) 2020/1828 is omgezet;
art. 119a van de Overgangswet laat oudere vorderingen onder het oude recht.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-- Wat er op de internetpagina moet staan (art. 3:305a lid 2 onder d). -/
@[artikel "3:305a" 2]
inductive Paginaonderdeel where
  /-- 1° -/
  | statuten
  /-- 2° -/
  | bestuursstructuur
  /-- 3° -/
  | verantwoordingToezicht
  /-- 4° -/
  | bestuursverslag
  /-- 5° -/
  | bezoldiging
  /-- 6° -/
  | doelstellingEnWerkwijze
  /-- 7° -/
  | standVanZaken
  /-- 8°, alleen als een bijdrage wordt gevraagd. -/
  | berekeningBijdrage
  /-- 9° -/
  | aansluitenEnBeeindigen
  deriving DecidableEq, Repr

/-- De onderdelen van art. 3:305a lid 2, na de aanhef (representatief). -/
@[artikel "3:305a" 2]
structure Waarborgen where
  /-- Voldoende representatief, gelet op achterban en omvang van de vorderingen. -/
  representatief : Bool := true
  /-- a: een toezichthoudend orgaan. De uitzondering voor een bestuur met niet-uitvoerende bestuurders is op 1 juli 2025 geschrapt, omdat art. 2:44a en 2:291a niet in werking zijn. Of zulke bestuurders toch als toezicht tellen, is invoer. -/
  toezicht : Bool := true
  /-- b -/
  inspraak : Bool := true
  /-- c: genoeg middelen en zeggenschap over de vordering. -/
  middelen : Bool := true
  /-- d -/
  pagina : List Paginaonderdeel := [.statuten, .bestuursstructuur, .verantwoordingToezicht, .bestuursverslag, .bezoldiging, .doelstellingEnWerkwijze, .standVanZaken, .berekeningBijdrage, .aansluitenEnBeeindigen]
  bijdrageGevraagd : Bool := false
  /-- e -/
  ervaring : Bool := true
  /-- f: de financier is een concurrent van de verweerder of afhankelijk van hem. -/
  financierVerdacht : Bool := false
  deriving DecidableEq, Repr

private def heeft (w : Waarborgen) (ps : List Paginaonderdeel) : Bool := ps.all fun p => w.pagina.contains p || (p == .berekeningBijdrage && !w.bijdrageGevraagd)

/-- De band met Nederland (art. 3:305a lid 3 onder b). Eén is genoeg. -/
@[artikel "3:305a" 3]
structure Rechtssfeer where
  /-- 1°: de meeste vertegenwoordigden wonen hier. -/
  meerderheidWoontHier : Bool := false
  /-- 2°: de verweerder woont hier, met bijkomende omstandigheden. -/
  verweerderHierMetOmstandigheden : Bool := false
  /-- 3° -/
  gebeurtenisHier : Bool := false
  deriving DecidableEq, Repr

def Rechtssfeer.nauw (r : Rechtssfeer) : Bool := r.meerderheidWoontHier || r.verweerderHierMetOmstandigheden || r.gebeurtenisHier

/-- Een stichting of vereniging met haar vordering. -/
@[artikel "3:305a" 1, artikel "3:305a" 3, artikel "3:305a" 5, artikel "3:305a" 6]
structure Eiserorganisatie where
  /-- Lid 1: een stichting, of een vereniging met volledige rechtsbevoegdheid. -/
  volledigRechtsbevoegd : Bool := true
  /-- Lid 1: gelijksoortige belangen, die zij volgens haar statuten behartigt. -/
  gelijksoortigEnStatutair : Bool := true
  waarborgen : Waarborgen := {}
  /-- Lid 3 a: bestuurders of oprichters hebben via de organisatie een winstoogmerk. -/
  winstoogmerk : Bool := false
  rechtssfeer : Rechtssfeer := { gebeurtenisHier := true }
  /-- Lid 3 c: voldoende geprobeerd er met overleg uit te komen. -/
  overlegGeprobeerd : Bool := true
  /-- Lid 5: bestuursverslag en jaarrekening, het verslag binnen acht dagen op de pagina. -/
  verslagEnJaarrekening : Bool := true
  /-- Het gaat om een consumentenbelang uit Richtlijn (EU) 2020/1828. -/
  consumentenrichtlijn : Bool := false
  /-- Lid 6: een ideëel doel met een zeer beperkt financieel belang, of de aard van de vordering of van de vertegenwoordigden geeft aanleiding. -/
  grondLichtRegime : Bool := false
  vordertSchadevergoeding : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:305a lid 2: aan alle waarborgen voldaan. De financieringseis (f) geldt alleen voor een belang uit de richtlijn. -/
@[artikel "3:305a" 2]
def Eiserorganisatie.waarborgenVoldaan (e : Eiserorganisatie) : Bool :=
  let w := e.waarborgen
  w.representatief && w.toezicht && w.inspraak && w.middelen && w.ervaring && !(e.consumentenrichtlijn && w.financierVerdacht) &&
    heeft w [.statuten, .bestuursstructuur, .verantwoordingToezicht, .bestuursverslag, .bezoldiging, .doelstellingEnWerkwijze, .standVanZaken, .berekeningBijdrage, .aansluitenEnBeeindigen]

/-- Art. 3:305a lid 6: het lichte regime, dat de rechter *kan* toepassen. Dan vervallen lid 2 onder a–e en lid 5, maar geld vorderen kan niet. Bij een consumentenbelang uit de richtlijn blijven c en van d de nummers 7° en 8° gelden. Leeskeuze: de aanhef van lid 2
(representatief) en onderdeel f blijven altijd gelden, omdat lid 6 alleen "onderdelen a tot en met e" noemt. -/
@[artikel "3:305a" 6]
def Eiserorganisatie.lichtRegime (e : Eiserorganisatie) : Bool :=
  let w := e.waarborgen
  e.grondLichtRegime && !e.vordertSchadevergoeding && w.representatief && (!e.consumentenrichtlijn || (w.middelen && heeft w [.standVanZaken, .berekeningBijdrage] && !w.financierVerdacht))

/-- Art. 3:305a: kan de rechter de organisatie ontvankelijk verklaren? Lid 1 en 3 gelden ook in het lichte regime. -/
@[artikel "3:305a" 1, artikel "3:305a" 2, artikel "3:305a" 3, artikel "3:305a" 5, artikel "3:305a" 6]
def Eiserorganisatie.ontvankelijk (e : Eiserorganisatie) : Bool :=
  e.volledigRechtsbevoegd && e.gelijksoortigEnStatutair && !e.winstoogmerk && e.rechtssfeer.nauw && e.overlegGeprobeerd && ((e.waarborgenVoldaan && e.verslagEnJaarrekening) || e.lichtRegime)

/-- **Wie schadevergoeding eist, ontkomt niet aan een raad van toezicht.** Het lichte regime geldt dan niet, hoe ideëel het doel ook is. -/
theorem art3_305a_schade (e : Eiserorganisatie) (h : e.vordertSchadevergoeding = true) (ht : e.waarborgen.toezicht = false) : e.ontvankelijk = false := by
  simp [Eiserorganisatie.ontvankelijk, Eiserorganisatie.lichtRegime, Eiserorganisatie.waarborgenVoldaan, h, ht]

/-- **Een actiegroep zonder toezichtsorgaan of website kan wel een verbod vragen.** -/
theorem art3_305a_actiegroep : Eiserorganisatie.ontvankelijk { waarborgen := { toezicht := false, inspraak := false, middelen := false, pagina := [], ervaring := false }, verslagEnJaarrekening := false, grondLichtRegime := true } = true := by decide

/-- **Een concurrent mag een massaclaim financieren zolang het geen consumentenzaak is.** Onderdeel f geldt alleen voor belangen uit de richtlijn; daarbuiten moet de rechter het via de zeggenschap (c) oplossen. -/
theorem art3_305a_financier : Eiserorganisatie.ontvankelijk { waarborgen := { financierVerdacht := true } } = true ∧
    Eiserorganisatie.ontvankelijk { waarborgen := { financierVerdacht := true }, consumentenrichtlijn := true } = false := by decide

/-- Art. 3:305a lid 3 onder c: twee weken na ontvangst van een verzoek om overleg is in elk geval genoeg gewacht. Korter kan ook genoeg zijn (`rechterVindtGenoeg`). -/
@[artikel "3:305a" 3]
def art3_305a_overlegGenoeg (verzoekOntvangen dagvaarding : Dag) (rechterVindtGenoeg : Bool) : Bool := rechterVindtGenoeg || decide (verzoekOntvangen + weken 2 ≤ dagvaarding)

/-- Wat gevorderd kan worden naast het gewone (art. 3:305a lid 4): openbaarmaking van de uitspraak, op kosten van wie de rechter aanwijst. Lid 7: de vordering staat in een centraal register. -/
@[artikel "3:305a" 4, artikel "3:305a" 7]
def art3_305a_openbaarmaking (gevorderd : Bool) : Bool := gevorderd

/-- Wie een collectieve vordering kan instellen (art. 3:305a–3:305c). -/
@[artikel "3:305a" 1, artikel "3:305b" 1, artikel "3:305b" 2, artikel "3:305c" 1, artikel "3:305c" 2, artikel "3:305ca"]
inductive CollectieveEiser where
  | organisatie (e : Eiserorganisatie)
  /-- Art. 3:305b: een publiekrechtelijke rechtspersoon (art. 2:1) waaraan de belangen zijn toevertrouwd. Alleen de overlegeis geldt. -/
  | overheid (belangToevertrouwd overlegGeprobeerd : Bool)
  /-- Art. 3:305c: een buitenlandse organisatie op de Europese lijst. Van art. 3:305a gelden lid 2 c, d (7° en 8°), e en f, en lid 3 b en c. -/
  | buitenlands (opLijst belangBehartigd : Bool) (w : Waarborgen) (rechtssfeer : Rechtssfeer) (overlegGeprobeerd : Bool)
  /-- Art. 3:305ca: wie voor zakelijke gebruikers van platforms optreedt (art. 14 van Verordening (EU) 2019/1150). Van art. 3:305a gelden lid 2 c, d (7° en 8°) en e, en lid 3 b en c. -/
  | platformhandel (eiser : VerordeningOnlineTussenhandel.Eiser) (eis : VerordeningOnlineTussenhandel.Eis) (w : Waarborgen) (rechtssfeer : Rechtssfeer) (overlegGeprobeerd : Bool)
  deriving DecidableEq, Repr

@[artikel "3:305a" 1, artikel "3:305b" 1, artikel "3:305b" 2, artikel "3:305c" 1, artikel "3:305c" 2, artikel "3:305ca"]
def CollectieveEiser.ontvankelijk : CollectieveEiser → Bool
  | .organisatie e => e.ontvankelijk
  | .overheid toevertrouwd overleg => toevertrouwd && overleg
  | .buitenlands lijst belang w sfeer overleg => lijst && belang && w.middelen && heeft w [.standVanZaken, .berekeningBijdrage] && w.ervaring && !w.financierVerdacht && sfeer.nauw && overleg
  | .platformhandel eiser eis w sfeer overleg => VerordeningOnlineTussenhandel.vorderingArt14 eiser eis && w.middelen && heeft w [.standVanZaken, .berekeningBijdrage] && w.ervaring && sfeer.nauw && overleg

/-- **Een winkeliersclub kan een platform laten stoppen, maar geen schade voor haar leden eisen**: art. 3:305ca geldt alleen voor de vordering van art. 14 van de verordening. Voor geld moet zij aan heel art. 3:305a voldoen. -/
theorem art3_305ca_geenSchade (e : VerordeningOnlineTussenhandel.Eiser) (w : Waarborgen) (r : Rechtssfeer) (o : Bool) : (CollectieveEiser.platformhandel e .schadevergoeding w r o).ontvankelijk = false := by
  simp [CollectieveEiser.ontvankelijk, VerordeningOnlineTussenhandel.art14_geenSchade]

/-- **Art. 3:305ca neemt de financierseis van lid 2 onder f niet over, maar een platform kan de club toch niet via het geld sturen**: dat verbiedt art. 14 lid 3 onder d van de verordening al. -/
theorem art3_305ca_financier (a b c d : Bool) (eis : VerordeningOnlineTussenhandel.Eis) (w : Waarborgen) (r : Rechtssfeer) (o : Bool) :
    (CollectieveEiser.platformhandel (.organisatie a b c true d) eis w r o).ontvankelijk = false := by
  simp [CollectieveEiser.ontvankelijk, VerordeningOnlineTussenhandel.art14_lid3_financier]

/-- **Ook een platformzaak vraagt geld, ervaring, overleg, een band met Nederland en een pagina met de stand van zaken.** Dat zijn de eisen die art. 3:305ca uit art. 3:305a overneemt. -/
theorem art3_305ca_eisen (e : VerordeningOnlineTussenhandel.Eiser) (eis : VerordeningOnlineTussenhandel.Eis) (w : Waarborgen) (r : Rechtssfeer) (o : Bool)
    (h : (CollectieveEiser.platformhandel e eis w r o).ontvankelijk = true) :
    w.middelen = true ∧ w.ervaring = true ∧ o = true ∧ r.nauw = true ∧ w.pagina.contains .standVanZaken = true ∧ (w.bijdrageGevraagd = true → w.pagina.contains .berekeningBijdrage = true) := by
  simp [CollectieveEiser.ontvankelijk, heeft] at h
  simp_all
  intro hb
  simp_all

/-- **Zonder ledenraad of raad van toezicht kan een club wel een platform aanpakken, maar geen gewone massaclaim beginnen.** -/
theorem art3_305ca_licht : let w : Waarborgen := { representatief := false, toezicht := false, inspraak := false }
    (CollectieveEiser.platformhandel (.organisatie true true false false true) .beeindigenOfVerbieden w { gebeurtenisHier := true } true).ontvankelijk = true ∧
      (CollectieveEiser.organisatie { waarborgen := w }).ontvankelijk = false := by decide

/-- **Een gemeente hoeft niet representatief te zijn en mag ook geld eisen**: art. 3:305b neemt lid 2 en 6 van art. 3:305a niet over. -/
theorem art3_305b_licht : (CollectieveEiser.overheid true true).ontvankelijk = true := rfl

vereist RichtlijnRepresentatieveVorderingen art "2" lid 1 voor Eiserorganisatie omdat "art. 3:305a lid 2 onder f en lid 6: welke belangen eronder vallen"
vereist RichtlijnRepresentatieveVorderingen art "5" lid 1 voor CollectieveEiser omdat "art. 3:305c: de lijst van bevoegde instanties"

/-- Wat het gerechtshof Den Haag op verzoek kan opleggen (art. 3:305d lid 1). -/
@[artikel "3:305d" 1]
inductive Hofmaatregel where
  /-- a: een overtreding van consumentenrecht laten staken. -/
  | staken
  /-- b: een gedragscode laten aanpassen die oneerlijke handelspraktijken bevordert. -/
  | gedragscodeAanpassen
  /-- c: de beschikking openbaar laten maken. -/
  | openbaarmaking
  /-- c: rectificatie, alleen bij een misleidende handelspraktijk (art. 6:193c–193g). De tekst zegt "op verzoek van de handelaar"; bedoeld lijkt: op verzoek van de organisatie, tegen de handelaar. -/
  | rectificatie
  deriving DecidableEq, Repr

/-- Art. 3:305d: kan het hof de maatregel opleggen? De verzoeker moet eerst hebben overlegd (lid 2); het hof beslist onverwijld (lid 3) en gaat ook over de tenuitvoerlegging en dwangsommen (lid 4). `gedragscodehouder`: het verzoek richt zich tegen de houder van een gedragscode. -/
@[artikel "3:305d" 1, artikel "3:305d" 2, artikel "3:305d" 3, artikel "3:305d" 4]
def Hofmaatregel.mogelijk (statutaireTaak overlegGeprobeerd overtreding gedragscodehouder misleidend : Bool) (m : Hofmaatregel) : Bool := statutaireTaak && overlegGeprobeerd && match m with
  | .staken => overtreding
  | .gedragscodeAanpassen | .openbaarmaking => gedragscodehouder
  | .rectificatie => misleidend

vereist WetHandhavingConsumentenbescherming voor Hofmaatregel omdat "art. 3:305d lid 1 onder a: de bepalingen in onderdeel a van de bijlage"

/-- De voorwaarden waaronder de minister een Nederlandse organisatie aanwijst om in andere landen te procederen (art. 3:305e lid 1 en 2). -/
@[artikel "3:305e" 1, artikel "3:305e" 2]
structure Aanwijzingsaanvraag where
  organisatie : Eiserorganisatie
  /-- a: behartigt consumentenbelangen uit bijlage I bij de richtlijn, volgens haar statuten. -/
  consumentenbelang : Bool
  /-- a: aantal maanden dat zij dat voor het verzoek openbaar deed. -/
  maandenActief : Nat
  /-- b -/
  financieringBekend : Bool
  /-- c: failliet, faillissement aangevraagd, surseance of bezig met een openbaar akkoord. -/
  inFinancieleProblemen : Bool
  deriving DecidableEq, Repr

/-- Art. 3:305e lid 2: de minister wijst aan. Van art. 3:305a gelden lid 2 a, b en d, lid 3 a en lid 5; ervaring (e), middelen (c) en representativiteit niet. -/
@[artikel "3:305e" 1, artikel "3:305e" 2, artikel "3:305e" 3, artikel "3:305e" 4]
def Aanwijzingsaanvraag.aangewezen (a : Aanwijzingsaanvraag) : Bool :=
  let o := a.organisatie
  o.volledigRechtsbevoegd && o.waarborgen.toezicht && o.waarborgen.inspraak && !o.winstoogmerk && o.verslagEnJaarrekening && a.consumentenbelang && decide (12 ≤ a.maandenActief) && a.financieringBekend && !a.inFinancieleProblemen &&
    heeft o.waarborgen [.statuten, .bestuursstructuur, .verantwoordingToezicht, .bestuursverslag, .bezoldiging, .doelstellingEnWerkwijze, .standVanZaken, .berekeningBijdrage, .aansluitenEnBeeindigen]

/-- **De minister kan een organisatie aanwijzen om in het buitenland te procederen die hier zelf niet ontvankelijk is**: naar ervaring, middelen en representativiteit kijkt hij niet. Elf maanden bestaan is wel te kort. -/
theorem art3_305e_lichter : let o : Eiserorganisatie := { waarborgen := { ervaring := false, middelen := false, representatief := false } }
    Aanwijzingsaanvraag.aangewezen ⟨o, true, 12, true, false⟩ = true ∧ o.ontvankelijk = false ∧ Aanwijzingsaanvraag.aangewezen ⟨o, true, 11, true, false⟩ = false := by decide

/-- Wie wordt aangewezen, heeft zijn bestuur, doel en werkwijze op de internetpagina staan. -/
theorem Aanwijzingsaanvraag.aangewezen_pagina (a : Aanwijzingsaanvraag) (h : a.aangewezen = true) :
    a.organisatie.waarborgen.pagina.contains .bestuursstructuur = true ∧
    a.organisatie.waarborgen.pagina.contains .doelstellingEnWerkwijze = true := by
  simp only [aangewezen, heeft, List.all_cons, Bool.and_eq_true] at h
  have hp := h.2
  simp_all

/-- Art. 3:305e lid 1: de aanwijzing eindigt vanzelf na vijf jaar. -/
@[artikel "3:305e" 1]
def art3_305e_geldt (aangewezenOp op : Dag) : Bool := decide (aangewezenOp ≤ op) && decide (op ≤ jarenLater aangewezenOp 5)

vereist RichtlijnRepresentatieveVorderingen art "4" lid 3 voor Aanwijzingsaanvraag omdat "art. 3:305e lid 1: de aanwijzing als bevoegde instantie"
vereist Faillissementswet art "369" lid 6 voor Aanwijzingsaanvraag omdat "art. 3:305e lid 2 onder c: de openbare akkoordprocedure"

end Wetgeving.BurgerlijkWetboek
