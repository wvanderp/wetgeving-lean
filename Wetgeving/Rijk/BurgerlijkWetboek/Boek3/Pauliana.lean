import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Verwantschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging

/-!
# Burgerlijk Wetboek Boek 3, titel 2: benadeling van schuldeisers, de pauliana (art. 3:45–3:48)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

De benadeelde schuldeiser moet bewijzen dat de schuldenaar het wist of behoorde te weten, en bij een handeling die niet om niet is ook de wederpartij. Bij verdachte handelingen in het laatste jaar draait art. 3:46 of 3:47 die bewijslast om. De
curator in een faillissement heeft een eigen pauliana in de Faillissementswet.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Nauwe banden (art. 3:46 lid 1 onder 3°–6° en lid 2–5) -/

/-- Wat iemand van een bepaalde natuurlijke persoon is. De richting telt: `pleegkind` is het pleegkind van die persoon, een pleegouder valt onder `ander`. Lid 2: een geregistreerde partner of levensgezel staat gelijk met een echtgenoot. Lid 3: een
pleegkind is wie duurzaam als eigen kind is verzorgd en opgevoed. -/
@[artikel "3:46" 2, artikel "3:46" 3]
inductive NaasteVanPersoon where
  | persoonZelf
  | echtgenootPartnerOfLevensgezel
  | pleegkind (duurzaamAlsEigenKind : Bool)
  | verwant (v : Verwantschap)
  | ander
  deriving DecidableEq, Repr

/-- Echtgenoot, pleegkind, of bloed- of aanverwant tot in de derde graad. Leeskeuze: "tot in de derde graad" is tot en met de derde graad. -/
@[artikel "3:46" 1, artikel "3:46" 2, artikel "3:46" 3]
def NaasteVanPersoon.inKring : NaasteVanPersoon → Bool
  | .echtgenootPartnerOfLevensgezel => true
  | .pleegkind duurzaam => duurzaam
  | .verwant v => v.totEnMet 3
  | .persoonZelf | .ander => false

/-- De persoon zelf of iemand uit zijn kring. -/
def NaasteVanPersoon.zelfOfKring (n : NaasteVanPersoon) : Bool := n == .persoonZelf || n.inKring

/-- Is iemand bestuurder, commissaris of aandeelhouder bij de rechtshandeling? -/
@[artikel "3:46" 4]
inductive Positie where
  | nooit
  | huidig
  /-- Geëindigd op deze dag. -/
  | geeindigd (op : Dag)
  deriving DecidableEq, Repr

/-- Art. 3:46 lid 4: ook wie het "minder dan een jaar vóór de rechtshandeling" is geweest, telt mee. -/
@[artikel "3:46" 4]
def Positie.telt (p : Positie) (verrichtOp : Dag) : Bool := match p with
  | .nooit => false
  | .huidig => true
  | .geeindigd op => decide (verrichtOp < jarenLater op 1)

/-- **Een half jaar voor de verkoop aftreden als bestuurder helpt niet, precies een jaar wel.** -/
theorem art3_46_afgetreden : let verkoop := Datum.nr ⟨2026, 6, 1⟩
    (Positie.geeindigd (Datum.nr ⟨2025, 6, 2⟩)).telt verkoop = true ∧ (Positie.geeindigd (Datum.nr ⟨2025, 6, 1⟩)).telt verkoop = false ∧ Positie.huidig.telt verkoop = true ∧ Positie.nooit.telt verkoop = false := by decide +kernel

/-- Aandelen, rechtstreeks of middellijk gehouden; `houder` is gezien vanuit de persoon om wie het gaat. Een aandeel dat binnen de kring is overgedragen, telt één keer: zie `overgedragenAandelen`. -/
@[artikel "3:46" 1, artikel "3:46" 4]
structure Kapitaaldeelname where
  houder : NaasteVanPersoon
  aantal : Nat
  positie : Positie := .huidig
  deriving DecidableEq, Repr

/-- Aandelen die de persoon zelf op de dag `op` aan `verkrijger` overdroeg. Zolang zijn oude positie volgens lid 4 nog telt, staan zij bij hem, en daarna bij de verkrijger. -/
@[artikel "3:46" 1, artikel "3:46" 4]
def overgedragenAandelen (verkrijger : NaasteVanPersoon) (aantal : Nat) (op verrichtOp : Dag) : Kapitaaldeelname :=
  if (Positie.geeindigd op).telt verrichtOp then ⟨.persoonZelf, aantal, .geeindigd op⟩ else ⟨verkrijger, aantal, .huidig⟩

/-- Wie in een rechtspersoon deelnemen (art. 3:46 lid 1). -/
@[artikel "3:46" 1]
structure Kapitaalbelang where
  /-- Alle geplaatste aandelen, uitgedrukt in gelijke delen van het kapitaal. -/
  geplaatst : Nat
  bezit : List Kapitaaldeelname
  deriving DecidableEq, Repr

/-- Nemen de persoon en zijn kring, "afzonderlijk of tezamen", voor ten minste de helft van het geplaatste kapitaal deel? -/
@[artikel "3:46" 1, artikel "3:46" 4]
def Kapitaalbelang.helft (k : Kapitaalbelang) (verrichtOp : Dag) : Bool :=
  let samen := ((k.bezit.filter fun a => a.houder.zelfOfKring && a.positie.telt verrichtOp).map (·.aantal)).sum
  decide (0 < samen) && decide (k.geplaatst ≤ 2 * samen)

/-- **Precies de helft is genoeg, en de aandelen van man en vrouw tellen samen.** Die van een vriend tellen niet, en ook niet die van wie nooit aandeelhouder was. -/
theorem art3_46_helft (op : Dag) : Kapitaalbelang.helft ⟨100, [⟨.persoonZelf, 50, .huidig⟩]⟩ op = true ∧ Kapitaalbelang.helft ⟨100, [⟨.persoonZelf, 49, .huidig⟩]⟩ op = false ∧
    Kapitaalbelang.helft ⟨100, [⟨.persoonZelf, 25, .huidig⟩, ⟨.echtgenootPartnerOfLevensgezel, 25, .huidig⟩]⟩ op = true ∧ Kapitaalbelang.helft ⟨100, [⟨.persoonZelf, 49, .huidig⟩, ⟨.ander, 51, .huidig⟩]⟩ op = false ∧
    Kapitaalbelang.helft ⟨100, [⟨.persoonZelf, 60, .nooit⟩]⟩ op = false ∧ Kapitaalbelang.helft ⟨1, [⟨.persoonZelf, 1, .huidig⟩]⟩ op = true ∧ Kapitaalbelang.helft ⟨0, []⟩ op = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Neemt de persoon zelf in het kapitaal deel, met hoe weinig ook? -/
@[artikel "3:46" 1, artikel "3:46" 4]
def Kapitaalbelang.zelfDeelnemer (k : Kapitaalbelang) (verrichtOp : Dag) : Bool := k.bezit.any fun a => a.houder == .persoonZelf && a.positie.telt verrichtOp && decide (0 < a.aantal)

/-- Een band tussen de schuldenaar en zijn wederpartij, zoals art. 3:46 lid 1 onder 3° tot en met 6° die indeelt. -/
@[artikel "3:46" 1, artikel "3:46" 5]
inductive Wederpartijband where
  /-- 3° a: de schuldenaar is een mens en handelt met iemand die dit van hem is. -/
  | naaste (n : NaasteVanPersoon)
  /-- 3° b: de schuldenaar is een mens en handelt met een rechtspersoon. `functies`: haar bestuurders en commissarissen; zij en de aandeelhouders gezien vanuit de schuldenaar. -/
  | eigenRechtspersoon (functies : List (NaasteVanPersoon × Positie)) (kapitaal : Kapitaalbelang)
  /-- 4° a: de schuldenaar is een rechtspersoon en handelt met een mens, die `n` is van iemand met de positie van bestuurder of commissaris van de schuldenaar. -/
  | kringVanBestuurder (n : NaasteVanPersoon) (bestuurderOfCommissaris : Positie)
  /-- 4° b en c: met een mens die, of wiens kring, aandelen in de schuldenaar heeft; gezien vanuit die mens. -/
  | kringVanAandeelhouder (kapitaal : Kapitaalbelang)
  /-- 5° a: de ene rechtspersoon is bestuurder van de andere. Lid 5: de bestuurder van een rechtspersoon-bestuurder staat met die gelijk. `keten`: elke stap van de ene naar de andere; één stap is rechtstreeks. -/
  | rechtspersoonBestuurt (keten : List Positie)
  /-- 5° b: iemand die `n` is van een mens met de positie van bestuurder van de ene rechtspersoon, heeft de positie van bestuurder van de andere. Commissarissen tellen hier niet. -/
  | gedeeldeBestuurder (n : NaasteVanPersoon) (vanDeEne vanDeAndere : Positie)
  /-- 5° c: een bestuurder (mens) of commissaris van de ene rechtspersoon; het kapitaal van de andere, gezien vanuit hem. -/
  | bestuurderMetKapitaal (bestuurderOfCommissaris : Positie) (kapitaalAndere : Kapitaalbelang)
  /-- 5° d: het kapitaal van beide rechtspersonen, gezien vanuit dezelfde mens of rechtspersoon, die zelf in beide moet deelnemen; een rechtspersoon heeft geen kring. Eén persoon voor wie het klopt, is genoeg. -/
  | zelfdeAandeelhouder (kapitaalEne kapitaalAndere : Kapitaalbelang)
  /-- 6° -/
  | groepsmaatschappij
  deriving DecidableEq, Repr

/-- Art. 3:46 lid 1 onder 3° tot en met 6°: is de band nauw genoeg voor het vermoeden? -/
@[artikel "3:46" 1, artikel "3:46" 4, artikel "3:46" 5]
def Wederpartijband.nauw (w : Wederpartijband) (verrichtOp : Dag) : Bool := match w with
  | .naaste n => n.inKring
  | .eigenRechtspersoon functies k => functies.any (fun f => f.1.zelfOfKring && f.2.telt verrichtOp) || k.helft verrichtOp
  | .kringVanBestuurder n p => n.zelfOfKring && p.telt verrichtOp
  | .kringVanAandeelhouder k => k.helft verrichtOp
  | .rechtspersoonBestuurt keten => !keten.isEmpty && keten.all (·.telt verrichtOp)
  | .gedeeldeBestuurder n een ander => n.zelfOfKring && een.telt verrichtOp && ander.telt verrichtOp
  | .bestuurderMetKapitaal p k => p.telt verrichtOp && k.helft verrichtOp
  | .zelfdeAandeelhouder een ander => een.zelfDeelnemer verrichtOp && een.helft verrichtOp && ander.zelfDeelnemer verrichtOp && ander.helft verrichtOp
  | .groepsmaatschappij => true

/-- **Verkoop aan een neef is niet verdacht, aan een oom wel**: een volle neef is verwant in de vierde graad, een oom in de derde. Ook de echtgenoot en een duurzaam verzorgd pleegkind tellen; een vriend of een kind dat even kwam logeren niet. -/
theorem art3_46_neef (op : Dag) : (Wederpartijband.naaste (.verwant ⟨2, 2⟩)).nauw op = false ∧ (Wederpartijband.naaste (.verwant ⟨2, 1⟩)).nauw op = true ∧ (Wederpartijband.naaste .echtgenootPartnerOfLevensgezel).nauw op = true ∧
    (Wederpartijband.naaste (.pleegkind true)).nauw op = true ∧ (Wederpartijband.naaste (.pleegkind false)).nauw op = false ∧ (Wederpartijband.naaste .ander).nauw op = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **De bv van je partner is verdacht zodra die er bestuurder of commissaris is, of jullie samen de helft hebben** (3° b). Eén bestuurder uit de kring is genoeg, ook als er een buitenstaander naast zit. -/
theorem art3_46_eigenBv (op : Dag) : let leeg : Kapitaalbelang := ⟨100, []⟩
    (Wederpartijband.eigenRechtspersoon [(.echtgenootPartnerOfLevensgezel, .huidig)] leeg).nauw op = true ∧ (Wederpartijband.eigenRechtspersoon [(.persoonZelf, .huidig)] leeg).nauw op = true ∧
    (Wederpartijband.eigenRechtspersoon [(.ander, .huidig), (.persoonZelf, .nooit)] leeg).nauw op = false ∧ (Wederpartijband.eigenRechtspersoon [] ⟨100, [⟨.persoonZelf, 50, .huidig⟩]⟩).nauw op = true ∧
    (Wederpartijband.eigenRechtspersoon [(.ander, .huidig), (.echtgenootPartnerOfLevensgezel, .huidig)] leeg).nauw op = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Verkoopt de bv aan het pleegkind van haar bestuurder, dan is dat verdacht; aan diens pleegouder niet** (4° a: "diens" pleegkind). Ook de bestuurder zelf telt, en wie of wiens kring de helft van de aandelen heeft (4° b en c). -/
theorem art3_46_pleegkindVanBestuurder (op : Dag) : (Wederpartijband.kringVanBestuurder (.pleegkind true) .huidig).nauw op = true ∧ (Wederpartijband.kringVanBestuurder .ander .huidig).nauw op = false ∧
    (Wederpartijband.kringVanBestuurder .persoonZelf .huidig).nauw op = true ∧ (Wederpartijband.kringVanBestuurder .persoonZelf .nooit).nauw op = false ∧
    (Wederpartijband.kringVanAandeelhouder ⟨100, [⟨.echtgenootPartnerOfLevensgezel, 50, .huidig⟩]⟩).nauw op = true ∧ (Wederpartijband.kringVanAandeelhouder ⟨100, [⟨.persoonZelf, 49, .huidig⟩]⟩).nauw op = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Wie de helft van twee bv's heeft, maakt hun onderlinge handel verdacht; de helft van één is niet genoeg** (5° d). Is hij van de ene ook bestuurder of commissaris, dan is de helft van de andere wel genoeg (5° c). -/
theorem art3_46_tweeBvs (op : Dag) : let zestig : Kapitaalbelang := ⟨100, [⟨.persoonZelf, 60, .huidig⟩]⟩; let tien : Kapitaalbelang := ⟨100, [⟨.persoonZelf, 10, .huidig⟩]⟩
    (Wederpartijband.zelfdeAandeelhouder zestig zestig).nauw op = true ∧ (Wederpartijband.zelfdeAandeelhouder zestig tien).nauw op = false ∧ (Wederpartijband.zelfdeAandeelhouder tien zestig).nauw op = false ∧
    (Wederpartijband.bestuurderMetKapitaal .huidig zestig).nauw op = true ∧ (Wederpartijband.bestuurderMetKapitaal .nooit zestig).nauw op = false ∧ (Wederpartijband.bestuurderMetKapitaal .huidig tien).nauw op = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Heeft je vader de ene bv en je zwager de andere, dan maakt dat hun handel niet verdacht zolang jij zelf niets hebt** (5° d: "dezelfde natuurlijke persoon, al dan niet tezamen met" zijn kring). Je moet in beide zelf aandelen hebben; één
aandeel is genoeg als je samen met je kring de helft haalt. -/
theorem art3_46_alleenKring (op : Dag) : let vader : Kapitaalbelang := ⟨100, [⟨.verwant ⟨1, 0⟩, 60, .huidig⟩]⟩; let zwager : Kapitaalbelang := ⟨100, [⟨.verwant ⟨1, 1⟩, 60, .huidig⟩]⟩; let samen : Kapitaalbelang := ⟨100, [⟨.persoonZelf, 1, .huidig⟩, ⟨.verwant ⟨1, 0⟩, 49, .huidig⟩]⟩
    let leeg : Kapitaalbelang := ⟨100, [⟨.persoonZelf, 0, .huidig⟩, ⟨.verwant ⟨1, 0⟩, 60, .huidig⟩]⟩
    vader.helft op = true ∧ zwager.helft op = true ∧ (Wederpartijband.zelfdeAandeelhouder vader zwager).nauw op = false ∧ (Wederpartijband.zelfdeAandeelhouder samen vader).nauw op = false ∧ (Wederpartijband.zelfdeAandeelhouder vader samen).nauw op = false ∧
    (Wederpartijband.zelfdeAandeelhouder samen leeg).nauw op = false ∧ (Wederpartijband.zelfdeAandeelhouder samen samen).nauw op = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Je aandelen of je bestuurszetel een half jaar voor de handel opgeven helpt niet, twee jaar ervoor wel** (lid 4), bij elke band waarin iemand bestuurder, commissaris of aandeelhouder is. -/
theorem art3_46_opgegeven : let handel := Datum.nr ⟨2026, 6, 1⟩; let kort := Positie.geeindigd (Datum.nr ⟨2025, 12, 1⟩); let lang := Positie.geeindigd (Datum.nr ⟨2024, 6, 1⟩)
    let zestig (p : Positie) : Kapitaalbelang := ⟨100, [⟨.persoonZelf, 60, p⟩]⟩
    let banden (p : Positie) : List Wederpartijband := [.eigenRechtspersoon [(.persoonZelf, p)] ⟨100, []⟩, .eigenRechtspersoon [] (zestig p), .kringVanBestuurder .persoonZelf p, .kringVanAandeelhouder (zestig p), .rechtspersoonBestuurt [p],
      .gedeeldeBestuurder .persoonZelf p .huidig, .gedeeldeBestuurder .persoonZelf .huidig p, .bestuurderMetKapitaal p (zestig .huidig), .bestuurderMetKapitaal .huidig (zestig p),
      .zelfdeAandeelhouder (zestig p) (zestig .huidig), .zelfdeAandeelhouder (zestig .huidig) (zestig p)]
    (zestig kort).helft handel = true ∧ (zestig lang).helft handel = false ∧ (banden kort).all (·.nauw handel) = true ∧ (banden lang).any (·.nauw handel) = false ∧
    Kapitaalbelang.zelfDeelnemer ⟨100, [⟨.persoonZelf, 1, lang⟩, ⟨.echtgenootPartnerOfLevensgezel, 60, .huidig⟩]⟩ handel = false := by decide +kernel

/-- **De aandelen snel op naam van je partner zetten helpt niet** (5° d en lid 4): een half jaar later neemt hij zelf nog in beide bv's deel. Na twee jaar niet meer, maar
dan is de band er vanuit de partner, die nu zelf in beide deelneemt. -/
theorem art3_46_aanPartner : let handel := Datum.nr ⟨2026, 6, 1⟩; let bv (op : Dag) : Kapitaalbelang := ⟨100, [overgedragenAandelen .echtgenootPartnerOfLevensgezel 60 op handel]⟩
    let kort := bv (Datum.nr ⟨2025, 12, 1⟩); let lang := bv (Datum.nr ⟨2024, 6, 1⟩)
    (Wederpartijband.zelfdeAandeelhouder kort kort).nauw handel = true ∧ (Wederpartijband.zelfdeAandeelhouder lang lang).nauw handel = false ∧ kort.helft handel = true ∧ lang.helft handel = true ∧
    (Wederpartijband.zelfdeAandeelhouder ⟨100, [⟨.persoonZelf, 60, .huidig⟩]⟩ ⟨100, [⟨.persoonZelf, 60, .huidig⟩]⟩).nauw handel = true := by decide +kernel

/-- **Een holding boven de holding telt ook** (5° a en lid 5): bestuurt C de bv B en B de bv A, dan is handel tussen A en C verdacht, maar niet als een van die stappen ontbreekt. Ook als de partner van de ene bestuurder de andere bestuurt (5° b), en
binnen een groep (6°). -/
theorem art3_46_keten (op : Dag) : (Wederpartijband.rechtspersoonBestuurt [.huidig]).nauw op = true ∧ (Wederpartijband.rechtspersoonBestuurt [.huidig, .huidig]).nauw op = true ∧
    (Wederpartijband.rechtspersoonBestuurt [.huidig, .nooit]).nauw op = false ∧ (Wederpartijband.rechtspersoonBestuurt []).nauw op = false ∧
    (Wederpartijband.gedeeldeBestuurder .echtgenootPartnerOfLevensgezel .huidig .huidig).nauw op = true ∧ (Wederpartijband.gedeeldeBestuurder .ander .huidig .huidig).nauw op = false ∧
    (Wederpartijband.gedeeldeBestuurder .persoonZelf .nooit .huidig).nauw op = false ∧ (Wederpartijband.gedeeldeBestuurder .persoonZelf .huidig .nooit).nauw op = false ∧ Wederpartijband.groepsmaatschappij.nauw op = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## De vordering (art. 3:45–3:48) -/

/-- Wie de handeling verrichtte (art. 3:48). -/
@[artikel "3:48"]
inductive Verrichter where
  | schuldenaar
  /-- Iemand die de schuld zelf niet heeft; `verhaalOpZijnGoed`: op zijn goed kan voor de schuld van een ander verhaal worden genomen, zoals na een hypotheek voor zijn broer. -/
  | ander (verhaalOpZijnGoed : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:48: wie geldt in art. 3:45–3:47 als schuldenaar? -/
@[artikel "3:48"]
def Verrichter.geldtAlsSchuldenaar : Verrichter → Bool
  | .schuldenaar => true
  | .ander verhaal => verhaal

/-- Een handeling die schuldeisers kan benadelen. -/
@[artikel "3:45" 1, artikel "3:46" 1, artikel "3:48"]
structure Benadelingshandeling where
  door : Verrichter := .schuldenaar
  zijdigheid : Zijdigheid := .meerzijdig
  omNiet : Bool := false
  /-- De schuldenaar was tot de handeling niet verplicht. -/
  onverplicht : Bool := true
  benadeeldInVerhaal : Bool := true
  verrichtOp : Dag
  /-- De dag waarop de schuldeiser de vernietigingsgrond inroept. -/
  ingeroepenOp : Dag
  /-- De dag waarop de schuldenaar zich tot de handeling verplichtte (art. 3:46 lid 1). Dan kan zij toch onverplicht zijn, zoals bij betalen voordat het moet. -/
  verplichtSinds : Option Dag := none
  /-- 1°: de schuldenaar geeft aanmerkelijk meer dan hij krijgt. -/
  waardeOnevenredig : Bool := false
  /-- 2°: betaling van of zekerheid voor een nog niet opeisbare schuld. -/
  nietOpeisbareSchuld : Bool := false
  /-- 3° tot en met 6°. -/
  banden : List Wederpartijband := []
  deriving DecidableEq, Repr

/-- Ligt een dag "binnen één jaar voor het inroepen van de vernietigingsgrond" (art. 3:46 lid 1 en 3:47)? Leeskeuze: dezelfde datum een jaar eerder telt nog mee. -/
@[artikel "3:46" 1, artikel "3:47"]
def art3_46_binnenJaar (dag ingeroepenOp : Dag) : Bool := decide (dag ≤ ingeroepenOp) && decide (ingeroepenOp ≤ jarenLater dag 1)

/-- Art. 3:46 lid 1: vermoeden van wetenschap aan beide zijden. Niet als de schuldenaar zich al voor de aanvang van het jaar tot de handeling had verplicht. -/
@[artikel "3:46" 1]
def Benadelingshandeling.vermoedenBeiden (b : Benadelingshandeling) : Bool :=
  art3_46_binnenJaar b.verrichtOp b.ingeroepenOp && b.verplichtSinds.all (art3_46_binnenJaar · b.ingeroepenOp) &&
    ((b.zijdigheid == .meerzijdig && b.waardeOnevenredig) || b.nietOpeisbareSchuld || b.banden.any (·.nauw b.verrichtOp))

/-- Art. 3:47: bij een handeling om niet in het laatste jaar wordt de wetenschap van de schuldenaar vermoed. Anders dan art. 3:46 vraagt dit artikel niet dat hij zich niet eerder had verplicht. -/
@[artikel "3:47"]
def Benadelingshandeling.vermoedenSchuldenaar (b : Benadelingshandeling) : Bool := b.vermoedenBeiden || (b.omNiet && art3_46_binnenJaar b.verrichtOp b.ingeroepenOp)

/-- Wat over de wetenschap vaststaat: bewezen, weerlegd of geen van beide. -/
structure Bewijs where
  bewezen : Bool := false
  weerlegd : Bool := false
  deriving DecidableEq, Repr

def Bewijs.vast (b : Bewijs) (vermoed : Bool) : Bool := b.bewezen || (vermoed && !b.weerlegd)

/-- Art. 3:45 lid 1 en 2: kan een benadeelde schuldeiser vernietigen? De wetenschap van de wederpartij is alleen nodig als de handeling niet om niet is en meerzijdig of gericht is. Of de vordering voor of na de handeling ontstond, maakt niet uit. -/
@[artikel "3:45" 1, artikel "3:45" 2, artikel "3:46" 1, artikel "3:47", artikel "3:48"]
def Benadelingshandeling.vernietigbaar (b : Benadelingshandeling) (schuldenaar wederpartij : Bewijs) : Bool :=
  b.door.geldtAlsSchuldenaar && b.onverplicht && b.benadeeldInVerhaal && schuldenaar.vast b.vermoedenSchuldenaar && (b.omNiet || b.zijdigheid == .eenzijdigOngericht || wederpartij.vast b.vermoedenBeiden)

/-- **Je huis verkopen aan een vriend die van niets weet, blijft staan; het hem schenken niet.** Voor de vernietigbaarheid doet zijn onwetendheid er bij een gift niet toe; zij telt wel voor wat hij moet teruggeven (lid 3, `art3_45_teruggave`). Een
gerichte eenzijdige handeling volgt de verkoop, een ongerichte de gift. -/
theorem art3_45_gift (v i : Dag) (s w : Bewijs) (hs : s.bewezen = true) (hw : w.bewezen = false) :
    Benadelingshandeling.vernietigbaar { verrichtOp := v, ingeroepenOp := i, omNiet := true } s w = true ∧ Benadelingshandeling.vernietigbaar { verrichtOp := v, ingeroepenOp := i } s w = false ∧
    Benadelingshandeling.vernietigbaar { verrichtOp := v, ingeroepenOp := i, zijdigheid := .eenzijdigGericht } s w = false ∧ Benadelingshandeling.vernietigbaar { verrichtOp := v, ingeroepenOp := i, zijdigheid := .eenzijdigOngericht } s w = true := by
  simp [Benadelingshandeling.vernietigbaar, Bewijs.vast, hs, hw, Benadelingshandeling.vermoedenBeiden, Verrichter.geldtAlsSchuldenaar]

/-- **Een verplichte betaling is met art. 3:45 nooit aan te tasten**, hoe goed beide partijen de gevolgen ook kenden. (Art. 47 Faillissementswet kent dat in faillissement wel.) -/
theorem art3_45_verplicht (b : Benadelingshandeling) (h : b.onverplicht = false) (s w : Bewijs) : b.vernietigbaar s w = false := by simp [Benadelingshandeling.vernietigbaar, h]

/-- **Wetenschap van beide kanten en benadeling zijn nodig**: weet de schuldenaar niets of lijdt niemand nadeel, dan blijft de verkoop staan. -/
theorem art3_45_eisen (v i : Dag) (s w : Bewijs) (hs : s.bewezen = true) (hw : w.bewezen = true) : let b : Benadelingshandeling := { verrichtOp := v, ingeroepenOp := i }
    b.vernietigbaar s w = true ∧ b.vernietigbaar {} w = false ∧ { b with benadeeldInVerhaal := false }.vernietigbaar s w = false := by
  simp [Benadelingshandeling.vernietigbaar, Bewijs.vast, hs, hw, Benadelingshandeling.vermoedenBeiden, Benadelingshandeling.vermoedenSchuldenaar, Verrichter.geldtAlsSchuldenaar]

/-- **Wie zijn huis verhypothekeerde voor de schuld van zijn broer en het dan weggeeft, geldt als schuldenaar** (art. 3:48); wie nergens voor instaat, niet. -/
theorem art3_48_hypotheekVoorBroer (v i : Dag) (w : Bewijs) : let b (d : Verrichter) : Benadelingshandeling := { door := d, verrichtOp := v, ingeroepenOp := i, omNiet := true }
    (b (.ander true)).vernietigbaar { bewezen := true } w = true ∧ (b (.ander false)).vernietigbaar { bewezen := true } w = false ∧ (b .schuldenaar).vernietigbaar { bewezen := true } w = true := by
  simp [Benadelingshandeling.vernietigbaar, Bewijs.vast, Verrichter.geldtAlsSchuldenaar]

/-- **Een jaar terug telt nog, een jaar en een dag niet.** Wat na het inroepen gebeurt, valt er ook buiten. -/
theorem art3_46_jaar : let i := Datum.nr ⟨2026, 3, 1⟩
    art3_46_binnenJaar (Datum.nr ⟨2025, 3, 1⟩) i = true ∧ art3_46_binnenJaar (Datum.nr ⟨2025, 2, 28⟩) i = false ∧ art3_46_binnenJaar i i = true ∧ art3_46_binnenJaar (i + 1) i = false := by decide +kernel

/-- **Verkoop onder de prijs, zekerheid voor een schuld die nog niet hoeft te worden betaald of verkoop aan je partner: in het laatste jaar moet jij bewijzen dat je van niets wist.** Niet als de verkoop ouder is of als je je al voor dat jaar had
verplicht; een belofte van binnen het jaar helpt niet. Een lage prijs telt alleen bij een overeenkomst. -/
theorem art3_46_verdacht : let i := Datum.nr ⟨2026, 3, 1⟩; let v := Datum.nr ⟨2025, 9, 1⟩; let oud := Datum.nr ⟨2025, 2, 28⟩
    let b : Benadelingshandeling := { verrichtOp := v, ingeroepenOp := i }; let laag : Benadelingshandeling := { b with waardeOnevenredig := true }
    b.vermoedenBeiden = false ∧ laag.vermoedenBeiden = true ∧ { b with nietOpeisbareSchuld := true }.vermoedenBeiden = true ∧ { b with banden := [.naaste .ander, .naaste .echtgenootPartnerOfLevensgezel] }.vermoedenBeiden = true ∧
    { laag with verrichtOp := oud }.vermoedenBeiden = false ∧ { laag with verplichtSinds := some oud }.vermoedenBeiden = false ∧ { laag with verplichtSinds := some (oud + 1) }.vermoedenBeiden = true ∧
    { laag with zijdigheid := .eenzijdigGericht }.vermoedenBeiden = false ∧ laag.vernietigbaar {} {} = true ∧ laag.vernietigbaar { weerlegd := true } {} = false ∧ laag.vernietigbaar {} { weerlegd := true } = false ∧
    laag.vernietigbaar { bewezen := true, weerlegd := true } {} = true := by decide +kernel

/-- **Een gift uit het laatste jaar is verdacht, ook als zij jaren eerder was beloofd**: art. 3:47 kent de uitzondering van art. 3:46 niet. Het vermoeden geldt alleen voor de schenker, en niet voor een oudere gift of een verkoop.
Het helpt de schuldeiser alleen als de gift toch onverplicht was, bijvoorbeeld omdat zij nog niet hoefde. Was de schenker er door zijn belofte rechtsgeldig toe verplicht, dan is zij niet te vernietigen (art. 3:45 lid 1). -/
theorem art3_47_beloofdeGift (s w : Bewijs) : let i := Datum.nr ⟨2026, 3, 1⟩
    let b : Benadelingshandeling := { verrichtOp := Datum.nr ⟨2025, 9, 1⟩, ingeroepenOp := i, omNiet := true, verplichtSinds := some (Datum.nr ⟨2020, 1, 1⟩), waardeOnevenredig := true }
    b.vermoedenSchuldenaar = true ∧ b.vermoedenBeiden = false ∧ { b with omNiet := false }.vermoedenSchuldenaar = false ∧ { b with verrichtOp := Datum.nr ⟨2025, 2, 28⟩ }.vermoedenSchuldenaar = false ∧
    { b with omNiet := false, verplichtSinds := none }.vermoedenSchuldenaar = true ∧ b.vernietigbaar {} {} = true ∧ { b with onverplicht := false }.vernietigbaar s w = false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, art3_45_verplicht _ rfl s w⟩

vereist Faillissementswet art "42" voor Benadelingshandeling.vernietigbaar omdat "de pauliana van de curator, naast art. 3:45"

/-! ## Het gevolg (art. 3:45 lid 3–5) -/

/-- Art. 3:45 lid 4: niet verder dan nodig om de benadeling van deze schuldeiser op te heffen, in euro. -/
@[artikel "3:45" 4]
def art3_45_omvang (waardeHandeling onverhaalbaar : Nat) : Nat := min waardeHandeling onverhaalbaar

theorem art3_45_nooitMeer (w o : Nat) : art3_45_omvang w o ≤ o ∧ art3_45_omvang w o ≤ w := ⟨Nat.min_le_right _ _, Nat.min_le_left _ _⟩

/-- Art. 3:45 lid 3 en 4: hoeveel de bevoordeelde na vernietiging moet teruggeven, in euro. `onverhaalbaar`: wat de schuldeiser door de handeling tekortkomt; meer hoeft nooit terug (lid 4). `peildag`: de dag van de vernietigingsverklaring of van het instellen van de vordering. `aangetoondNietGebaat`: voor welk bedrag hij aantoont op een dag niet
(meer) door de handeling gebaat te zijn. Dat helpt alleen bij een handeling om niet en als hij van de benadeling wist noch behoorde te weten. -/
@[artikel "3:45" 3, artikel "3:45" 4]
def art3_45_teruggave (ontvangen onverhaalbaar : Nat) (omNiet wistOfBehoordeTeWeten : Bool) (peildag : Dag) (aangetoondNietGebaat : Dag → Nat) : Nat :=
  art3_45_omvang (if omNiet && !wistOfBehoordeTeWeten then ontvangen - aangetoondNietGebaat peildag else ontvangen) onverhaalbaar

/-- **Is het geschonken geld pas na de verklaring van de schuldeiser opgemaakt, dan moet het terug.** Was de helft toen al op, dan alleen de andere helft. Wie niets aantoont, wie de benadeling had moeten zien en wie ervoor betaalde, geeft alles
terug. Dit geldt als de schuldeiser minstens zoveel tekortkomt; anders is zijn tekort de grens (`art3_45_tekort`). -/
theorem art3_45_opgemaakt : let opNaDag (d : Dag) (op : Dag) : Nat := if d ≤ op then 10000 else 0
    art3_45_teruggave 10000 10000 true false 50 (opNaDag 51) = 10000 ∧ art3_45_teruggave 10000 10000 true false 50 (opNaDag 50) = 0 ∧ art3_45_teruggave 10000 10000 true false 50 (fun _ => 5000) = 5000 ∧
    art3_45_teruggave 10000 10000 true false 50 (fun _ => 0) = 10000 ∧ art3_45_teruggave 10000 10000 true true 50 (opNaDag 50) = 10000 ∧ art3_45_teruggave 10000 10000 false false 50 (opNaDag 50) = 10000 := by decide

/-- **Van een gift van 300 hoeft maar 200 terug als de schuldeiser 200 tekortkomt** (lid 4), ook van wie de benadeling kende of ervoor betaalde. Heeft de begiftigde nog maar voor 150 voordeel, dan is dat de grens; de 150 die al op is, gaat niet
nog eens van het tekort af. -/
theorem art3_45_tekort (d : Dag) (n : Dag → Nat) : art3_45_teruggave 300 200 true false d (fun _ => 0) = 200 ∧ art3_45_teruggave 300 200 true true d n = 200 ∧ art3_45_teruggave 300 200 false false d n = 200 ∧
    art3_45_teruggave 300 200 true false d (fun _ => 150) = 150 := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 3:45 lid 4: gold de handeling op dag `op` tegenover deze schuldeiser? Wie wegens benadeling vernietigt, doet dat "slechts te zijnen behoeve": voor hem werkt de vernietiging terug (art. 3:53), voor alle anderen is er niet vernietigd. -/
@[artikel "3:45" 4]
def art3_45_goldTegenover (verricht : Dag) (vernietigdOp : Option Dag) (vernietiger schuldeiser : Nat) (op : Dag) : Bool :=
  art3_53_goldOp verricht (if schuldeiser == vernietiger then vernietigdOp else none) op

/-- **Vernietigt de bank de schenking, dan heeft de bakker daar niets aan**: tegenover hem blijft zij gelden, terwijl een gewone vernietiging voor iedereen werkt. De bank krijgt niet meer terug dan zij tekortkomt. -/
theorem art3_45_alleenVoorHem (v d op bank bakker : Nat) (h : v ≤ op) (hb : bakker ≠ bank) : art3_45_goldTegenover v (some d) bank bank op = false ∧ art3_45_goldTegenover v (some d) bank bakker op = true ∧
    art3_53_goldOp v (some d) op = false ∧ art3_45_omvang 300 200 = 200 ∧ art3_45_omvang 200 300 = 200 := by
  simp [art3_45_goldTegenover, art3_53_goldOp, art3_45_omvang, h, hb]

/-- Art. 3:45 lid 5: voor welk bedrag een derde zijn recht op een goed behoudt. Te goeder trouw en anders dan om niet: helemaal. Te goeder trouw en om niet: voor zover hij aantoont op de dag van het opeisen niet gebaat te zijn. Anders niets. -/
@[artikel "3:45" 5]
def art3_45_derdeHoudt (teGoederTrouw omNiet : Bool) (waarde : Nat) (opgeeistOp : Dag) (aangetoondNietGebaat : Dag → Nat) : Nat :=
  if !teGoederTrouw then 0 else if omNiet then min waarde (aangetoondNietGebaat opgeeistOp) else waarde

/-- **Een koper te goeder trouw houdt alles; wie het kreeg, houdt het voor zover hij er niets meer aan heeft op de dag van het opeisen.** Is hij van de 100 nog voor 40 gebaat, dan is hij voor 60 beschermd. Wie te kwader trouw is, houdt niets. -/
theorem art3_45_derde (o : Bool) (n : Dag → Nat) : art3_45_derdeHoudt true false 100 50 n = 100 ∧ art3_45_derdeHoudt true true 100 50 (fun _ => 60) = 60 ∧ art3_45_derdeHoudt true true 100 50 (fun d => if d ≤ 50 then 0 else 100) = 0 ∧
    art3_45_derdeHoudt true true 100 50 (fun _ => 150) = 100 ∧ art3_45_derdeHoudt false o 100 50 n = 0 := ⟨rfl, by decide, by decide, by decide, rfl⟩

end Wetgeving.BurgerlijkWetboek
