import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Gemeenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Volmacht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Beschermingsmaatregelen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.VoogdijBewind

/-!
# Burgerlijk Wetboek Boek 1, titel 19: onderbewindstelling ter bescherming van meerderjarigen (art. 1:431–1:449)

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>

Verzoekers, benoeming, begin en einde staan in `Beschermingsmaatregelen.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Instelling en omvang (art. 1:431–1:434) -/

/-- Een verzoek om bewind. -/
@[artikel "1:431" 1, artikel "1:431" 5]
structure Bewindsverzoek where
  grond : Beschermingsgrond
  /-- Niet in staat zijn vermogensrechtelijke belangen ten volle behoorlijk waar te nemen. -/
  nietInStaat : Bool
  /-- Art. 1:431 lid 1 b vraagt dat dit tijdelijk is; onder a mag het ook duurzaam zijn. -/
  tijdelijk : Bool := false
  /-- Gevraagd voor een bepaalde tijd. -/
  bepaaldeTijd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:431 lid 1: wegens de lichamelijke of geestelijke toestand voor bepaalde of onbepaalde tijd; wegens verkwisting of schulden alleen tijdelijk. -/
@[artikel "1:431" 1]
def Bewindsverzoek.kan (b : Bewindsverzoek) : Bool :=
  b.nietInStaat && Beschermingsmaatregel.bewind.grond b.grond && (b.grond != .verkwistingOfSchulden || (b.tijdelijk && b.bepaaldeTijd))

/-- **Schuldenbewind voor onbepaalde tijd bestaat niet.** Het kan wel telkens worden verlengd (art. 1:449 lid 3). -/
theorem art1_431_schulden (n t : Bool) : ({ grond := .verkwistingOfSchulden, nietInStaat := n, tijdelijk := t } : Bewindsverzoek).kan = false := by cases n <;> cases t <;> decide

/-- Een goed van de betrokkene, wat het bewind betreft. -/
@[artikel "1:431" 5, artikel "1:433" 1, artikel "1:434" 1]
structure Bewindsgoed where
  aangewezen : Bool
  /-- Zaaksvervanging, vruchten en andere voordelen van een goed onder bewind (art. 1:433 lid 1). -/
  voortgekomenUitAangewezen : Bool := false
  /-- Een gemeenschapsgoed dat alleen de echtgenoot bestuurt. -/
  bestuurtAlleenEchtgenoot : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:431 lid 5, 1:433 en 1:434 lid 1: wat onder het bewind valt. De rechter wijst de goederen ambtshalve aan en kan later uitbreiden of beperken. -/
@[artikel "1:431" 5, artikel "1:433" 1, artikel "1:433" 2, artikel "1:434" 1]
def Bewindsgoed.onderBewind (g : Bewindsgoed) (andersBepaald : Bool := false) : Bool := !g.bestuurtAlleenEchtgenoot && (g.aangewezen || (g.voortgekomenUitAangewezen && !andersBepaald))

/-! ## Het adviesrecht van de gemeente (art. 1:432a) -/

/-- Een schuldenbewind in een gemeente. -/
@[artikel "1:432a" 1, artikel "1:432a" 2, artikel "1:432a" 3]
structure Gemeenteadvies where
  /-- Lid 1: het college heeft gemeld dat het wil adviseren en dat niet ingetrokken. -/
  collegeWilAdviseren : Bool
  grond : Beschermingsgrond
  /-- Lid 3: bij een lichamelijke of geestelijke toestand zijn er ook problematische schulden. -/
  ookSchulden : Bool := false
  deriving DecidableEq, Repr

/-- Moet of kan de rechter de bewindvoerder verplichten de stukken te sturen? -/
@[artikel "1:432a" 1, artikel "1:432a" 2, artikel "1:432a" 3]
inductive Stukkenplicht where
  | moet
  | kan
  | niet
  deriving DecidableEq, Repr

@[artikel "1:432a" 1, artikel "1:432a" 2, artikel "1:432a" 3]
def Gemeenteadvies.stukken (g : Gemeenteadvies) : Stukkenplicht :=
  if !g.collegeWilAdviseren then .niet else match g.grond with
    | .verkwistingOfSchulden => .moet
    | .toestand => if g.ookSchulden then .kan else .niet
    | .drankOfDrugs => .niet

/-- Lid 2, 4 en 5: de termijnen: twee weken om het college te berichten, drie maanden voor boedelbeschrijving en plan van aanpak, en vier weken voor het advies na ontvangst. -/
@[artikel "1:432a" 2, artikel "1:432a" 4, artikel "1:432a" 5]
def art1_432a_termijnen (instelling stukkenOntvangen : Dag) : Option Dag × Option Dag × Option Dag :=
  (AlgemeneTermijnenwet.einddag instelling (.weken 2), AlgemeneTermijnenwet.einddag instelling (.maanden 3), AlgemeneTermijnenwet.einddag stukkenOntvangen (.weken 4))

/-- Lid 6: alleen bij een advies dat een lichtere voorziening volstaat, moet de rechter opnieuw beslissen. Het college kan niet in beroep. Lid 7: het mag voor het advies gezondheidsgegevens verwerken (uitzondering op art. 9 van de AVG). -/
@[artikel "1:432a" 6, artikel "1:432a" 7]
def art1_432a_nieuweBeslissing (adviesLichterVolstaat : Bool) : Bool := adviesLichterVolstaat

/-- **De gemeente die zelf om het schuldenbewind vroeg, kan het daarna laten heroverwegen**, maar tegen de uitkomst kan zij niets doen. -/
theorem art1_432a_dubbeleRol : Beschermingsmaatregel.bewind.magVerzoeken .college .nu .verkwistingOfSchulden = true ∧
    (⟨true, .verkwistingOfSchulden, false⟩ : Gemeenteadvies).stukken = .moet := by decide

vereist WetboekVanBurgerlijkeRechtsvordering art "266" voor Gemeenteadvies omdat "art. 1:432a lid 1 en 1:436 lid 1: de bevoegde rechtbank"
vereist WetboekVanBurgerlijkeRechtsvordering art "806" lid 1 voor art1_432a_nieuweBeslissing omdat "art. 1:432a lid 6: het hoger beroep dat het college niet heeft"

/-! ## De bewindvoerder aan het werk (art. 1:436 en 1:438–1:444) -/

/-- Art. 1:436 lid 1 en 3: wat de bewindvoerder zo spoedig mogelijk moet laten vastleggen. -/
@[artikel "1:436" 1, artikel "1:436" 3]
inductive Bewindspublicatie where
  /-- Beschrijving van de goederen, afschrift naar de griffie. -/
  | beschrijving
  /-- In de openbare registers, bij registergoederen. -/
  | openbareRegisters
  /-- In het handelsregister, bij een onderneming of een aandeel in een vennootschap onder firma. -/
  | handelsregister
  deriving DecidableEq, Repr

@[artikel "1:436" 1, artikel "1:436" 3]
def art1_436_verplicht (registergoed onderneming : Bool) : List Bewindspublicatie :=
  .beschrijving :: (if registergoed then [.openbareRegisters] else []) ++ (if onderneming then [.handelsregister] else [])

/-- Art. 1:436 lid 2: de vereenvoudigde verklaring (art. 1:339) en de zekerheid (art. 1:363 en 1:364) van de voogd gelden ook hier. Lid 5 en 6: de kantonrechter kan hem horen en zijn boeken inzien. -/
@[artikel "1:436" 2, artikel "1:436" 5, artikel "1:436" 6]
def art1_436_vanToepassing (artikelnummer : Nat) : Bool := [339, 363, 364].contains artikelnummer

vereist Handelsregisterwet2007 voor art1_436_verplicht omdat "art. 1:436 lid 3: inschrijving in het handelsregister"

/-- Art. 1:438: beheren doet de bewindvoerder. Beschikken kan de rechthebbende met zijn medewerking of met machtiging van de kantonrechter. -/
@[artikel "1:438" 1, artikel "1:438" 2]
def art1_438_magZelf (beschikken medewerkingBewindvoerder machtiging : Bool) : Bool := beschikken && (medewerkingBewindvoerder || machtiging)

/-- Art. 1:439: een ongeldige handeling van de rechthebbende raakt de wederpartij of verkrijger alleen als die het bewind kende of had moeten kennen. -/
@[artikel "1:439" 1, artikel "1:439" 2]
def art1_439_tegenTeWerpen (ongeldig kendeOfHadMoetenKennen : Bool) : Bool := ongeldig && kendeOfHadMoetenKennen

/-- Art. 1:440: een schuld die de rechthebbende zonder medewerking maakte bij wie van het bewind wist of moest weten, is niet te verhalen op goederen onder bewind, ook niet erna. Bij bewind over alles ook niet op goederen die er toen nog niet onder vielen. -/
@[artikel "1:440" 1, artikel "1:440" 2]
def art1_440_verhaal (volgens438 kendeOfHadMoetenKennen goedOnderBewind bewindOverAlles : Bool) : Bool := volgens438 || !kendeOfHadMoetenKennen || !(goedOnderBewind || bewindOverAlles)

/-- **Publicatie maakt het verschil.** Schuldenbewind staat in het openbare register, dus een webwinkel die toch op krediet levert had dat kunnen weten; staat het bewind er niet in, dan kan de verkoper zijn geld meestal wel halen. Wat iemand "had behoren te kennen" is een oordeel van de rechter. -/
theorem art1_440_kenbaar (g a : Bool) : art1_440_verhaal false false g a = true ∧ art1_440_verhaal false true true a = false := by simp [art1_440_verhaal]

/-- Handelingen waarvoor de bewindvoerder toestemming of machtiging nodig heeft. -/
@[artikel "1:441" 2]
inductive Bewindshandeling where
  /-- Onder a: beschikken, tenzij een gewone beheersdaad of op rechterlijk bevel. Anders dan bij de voogd is er geen uitzondering voor geld. -/
  | beschikken (beheersdaadOfBevel : Bool)
  /-- Onder b. -/
  | aannemenMetLast
  /-- Onder c. -/
  | lenenOfBorg
  /-- Onder d. -/
  | onverdeeldAfspreken
  /-- Onder e; `rv87`: een schikking ter zitting. -/
  | schikken (waarde : Nat) (rv87 : Bool)
  /-- Onder f: door de kantonrechter aangewezen (ook art. 1:433 lid 2). -/
  | aangewezen
  /-- Lid 4: een verdeling, ook op rechterlijk bevel. -/
  | verdelen
  | overig
  deriving DecidableEq, Repr

@[artikel "1:441" 1, artikel "1:441" 2, artikel "1:441" 4]
def Bewindshandeling.toestemmingNodig : Bewindshandeling → Bool
  | .beschikken gewoon => !gewoon
  | .schikken waarde rv87 => !(rv87 || decide (waarde ≤ 700))
  | .overig => false
  | _ => true

/-- Art. 1:441 lid 2 en 3: toestemming van de rechthebbende volstaat. Pas als hij dat niet kan of niet wil, is de kantonrechter nodig, die ook een doorlopende machtiging kan geven. -/
@[artikel "1:441" 2, artikel "1:441" 3, artikel "1:443", artikel "1:456"]
inductive Goedkeuring where
  | rechthebbende
  | kantonrechter
  deriving DecidableEq, Repr

@[artikel "1:441" 2, artikel "1:441" 3]
def art1_441_mag (h : Bewindshandeling) (g : Option Goedkeuring) (rechthebbendeKanEnWil : Bool) : Bool := !h.toestemmingNodig || match g with
  | some .rechthebbende => rechthebbendeKanEnWil
  | some .kantonrechter => !rechthebbendeKanEnWil
  | none => false

/-- **De bewindvoerder vraagt het eerst aan de betrokkene, de voogd en de curator altijd aan de rechter.** Zolang de rechthebbende zelf kan en wil beslissen, is er voor de kantonrechter geen rol. -/
theorem art1_441_eerstRechthebbende : art1_441_mag (.beschikken false) (some .rechthebbende) true = true ∧ (Voogdhandeling.beschikken false).kantonrechterNodig = true := by decide

/-- **Beleggen kan de bewindvoerder zonder toestemming, de voogd en de curator niet.** Art. 1:441 kent geen tegenhanger van art. 1:350 lid 2; het moet wel doelmatig zijn. De tekst geeft beleggen dan ook niet als een van de handelingen a tot en met f; is de belegging meer dan een gewone
beheersdaad, dan valt zij onder a. -/
theorem art1_441_beleggen : (Bewindshandeling.beschikken true).toestemmingNodig = false ∧ (Voogdhandeling.beleggen false).kantonrechterNodig = true := by decide

/-- Art. 1:441 lid 2 met art. 3:183 lid 1: hoe de bewindvoerder aan een verdeling meedoet. Met de vereiste toestemming of machtiging telt hij als iemand met vrij beheer. -/
@[artikel "1:441" 2]
def art1_441_deelname (toestemmingOfMachtiging : Bool) : Deelname := .bewindvoerder toestemmingOfMachtiging

/-- **Met machtiging verdeelt de bewindvoerder een erfenis zonder notaris; voor een kind is die wel nodig.** -/
theorem art1_441_verdeling : vereisteVerdelingsvorm [.vrijBeheer, art1_441_deelname true] = .vormvrij ∧ vereisteVerdelingsvorm [.vrijBeheer, art1_441_deelname false] = .notarieelMetGoedkeuring := by decide

/-- Art. 1:441 lid 5: alleen de bewindvoerder kan een erfenis aanvaarden, en zuiver alleen met toestemming van de rechthebbende; de kantonrechter kan die niet geven. -/
@[artikel "1:441" 5]
def art1_441_zuiverAanvaarden (toestemmingRechthebbende : Bool) : Bool := toestemmingRechthebbende

/-- Art. 1:442 lid 1: wat de bewindvoerder doet, bindt volgens de regels over volmacht (Boek 3, titel 3; `art1_442_bindt`); beperkingen van zijn bevoegdheid gelden niet tegen een wederpartij die ze niet kende. Lid 2: de rechthebbende staat in voor de schulden, maar kan goederen onder bewind aanwijzen als die genoeg zijn. -/
@[artikel "1:442" 1, artikel "1:442" 2]
def art1_442_overigVermogenVrij (goederenAangewezen voldoendeVerhaal : Bool) : Bool := goederenAangewezen && voldoendeVerhaal

/-- Art. 1:442 lid 1 met art. 3:66 en 3:69–3:71: bindt de handeling van de bewindvoerder de rechthebbende? Overschrijdt hij zijn bevoegdheid, dan helpt dat de rechthebbende niet tegen een wederpartij die de beperking niet kende. -/
@[artikel "1:442" 1]
def art1_442_bindt (binnenBevoegdheid wederpartijKendeBeperking : Bool) (bekrachtigd : Option Bekrachtiging := none) : Bool :=
  Vertegenwoordiging.gebonden { toereikend := binnenBevoegdheid || !wederpartijKendeBeperking, bekrachtigd := bekrachtigd }

/-- Art. 1:443 en 1:456: voor hij procedeert kan de bewindvoerder of mentor zich laten machtigen, door de betrokkene of anders de kantonrechter. Dat hoeft niet; anders dan de voogd (art. 1:349) is hij zonder machtiging ontvankelijk. -/
@[artikel "1:443", artikel "1:456"]
def art1_443_ontvankelijk (_gemachtigd : Bool) : Bool := true

/-- Art. 1:444 en 1:454 lid 2: aansprakelijk bij tekortschieten in de zorg van een goed bewindvoerder of mentor, tenzij het hem niet is toe te rekenen. -/
@[artikel "1:444", artikel "1:454" 2]
def beschermerAansprakelijk (schietTekort toerekenbaar : Bool) : Bool := schietTekort && toerekenbaar

/-! ## Rekening en loon (art. 1:445–1:448) -/

/-- Art. 1:445 lid 1–4: elk jaar en aan het einde rekening aan de rechthebbende, ten overstaan van de kantonrechter; kan de rechthebbende dat niet, dan aan de kantonrechter zelf. Die kan van de periodieke rekening vrijstellen. -/
@[artikel "1:445" 1, artikel "1:445" 2, artikel "1:445" 3, artikel "1:445" 4, artikel "1:445" 5]
def art1_445_aanKantonrechter (rechthebbendeKanOpnemen bekendWieRechthebbendeIs : Bool) : Bool := !rechthebbendeKanOpnemen || !bekendWieRechthebbendeIs

/-- Art. 1:446 lid 1: de netto-opbrengst na aftrek van de beloning gaat naar de rechthebbende. Lid 2 en 3: aan het einde draagt hij alles af, maar hij mag wachten tot zijn saldo is betaald. -/
@[artikel "1:446" 1, artikel "1:446" 2, artikel "1:446" 3]
def art1_446_uitkering (nettoVruchten beloning : Nat) : Nat := nettoVruchten - beloning

/-- Art. 1:447 lid 2: twee bewindvoerders delen het loon naar de betekenis van hun werk; `naarEvenredigheid` verdeelt het. Lid 1: de hoogte volgt uit een ministeriële regeling (zo ook voor de curator en de mentor, art. 1:386 lid 1 en 1:460 lid 2). -/
@[artikel "1:447" 1, artikel "1:447" 2]
def art1_447_deel (loon werkEen werkAnder : Nat) : Nat := loon * werkEen / (werkEen + werkAnder)

/-- Art. 1:448 lid 5: na ontslag om gewichtige redenen kan de kantonrechter verdere rekening achterwege laten en de administratie en goederen in beslag nemen. Dat geldt ook voor de curator (art. 1:385 lid 1 onder d). -/
@[artikel "1:448" 5]
def art1_448_beslagMogelijk (ontslagGewichtigeRedenen voldoetNietMeer : Bool) : Bool := ontslagGewichtigeRedenen || voldoetNietMeer

end Wetgeving.BurgerlijkWetboek
