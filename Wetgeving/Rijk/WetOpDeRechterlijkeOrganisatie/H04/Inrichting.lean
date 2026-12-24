import Wetgeving.Rijk.WetOpDeRechterlijkeIndeling.H01.Arrondissementen
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Opsporing
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H04.Taken

/-!
# Wet op de rechterlijke organisatie, hoofdstuk 4, afdeling 2 en 3 (art. 130–144): inrichting van het openbaar ministerie

Art. 139b (het verdelingsreglement) staat in `H02/Zittingsplaatsen.lean`; art. 143 en 144 staan in `H03/ProcureurGeneraal.lean` en `H02/Algemeen.lean`.

Bron: BWBR0001830, toestand 2023-07-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001830/2024-02-09>
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

open Wetgeving.WetOpDeRechterlijkeIndeling (Rechtbank)

/-! ## Het College van procureurs-generaal (art. 130–133) -/

/-- De samenstelling van het College. -/
@[artikel "130" 1, artikel "130" 3, artikel "130" 4]
structure Collegesamenstelling where
  leden : Nat
  /-- Procureurs-generaal die geen rechterlijk ambtenaar zijn. -/
  nietRechterlijk : Nat
  voorzitterRechterlijk : Bool
  deriving DecidableEq, Repr

/-- Art. 130 lid 3 en 4: drie tot vijf leden, hooguit één zonder rechterlijke aanstelling, en die is geen voorzitter. -/
@[artikel "130" 3, artikel "130" 4]
def Collegesamenstelling.geldig (c : Collegesamenstelling) : Bool :=
  decide (3 ≤ c.leden) && decide (c.leden ≤ 5) && decide (c.nietRechterlijk ≤ 1) && c.voorzitterRechterlijk

/-- Art. 130 lid 3: een voorzitter blijft telkens hooguit drie jaar en kan eenmaal worden herbenoemd. -/
@[artikel "130" 3]
def voorzitterschapToegestaan (perioden : List Nat) : Bool := decide (perioden.length ≤ 2) && perioden.all fun j => decide (j ≤ 3)

/-- Dus hooguit zes jaar in totaal. -/
theorem voorzitter_zesJaar (p : List Nat) (h : voorzitterschapToegestaan p = true) : p.sum ≤ 6 := by
  simp only [voorzitterschapToegestaan, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hl, ha⟩ := h
  match p, hl, ha with
  | [], _, _ => simp
  | [a], _, ha => have := ha a (by simp); simp; omega
  | [a, b], _, ha => have := ha a (by simp); have := ha b (by simp); simp; omega
  | _ :: _ :: _ :: _, hl, _ => simp at hl

/-- Art. 131 lid 1–3: de beslissing van het College: ten minste drie leden, meerderheid, bij staking de voorzitter. -/
@[artikel "131" 1, artikel "131" 2, artikel "131" 3]
def collegebeslissing (s : Stemming) : Option Bool := if 3 ≤ s.aanwezig then s.uitslag else none

/-- **Bestaat het College uit drie leden, dan legt één afwezige het stil.** De Raad voor de rechtspraak kan met drie leden wel met twee beslissen
(art. 87 lid 1). -/
theorem college_drieLeden (s : Stemming) (h : s.aanwezig < 3) : collegebeslissing s = none := by
  simp only [collegebeslissing]
  exact ite_eq_right (by omega)

/-- **De stem van de voorzitter telt alleen dubbel als er precies vier leden zijn.** -/
theorem college_staking (s : Stemming) (h3 : 3 ≤ s.aanwezig) (h5 : s.aanwezig ≤ 5) (h : s.voor = s.tegen) : s.aanwezig = 4 := by
  simp only [Stemming.aanwezig] at *
  omega

/-- Een voorgenomen beslissing van het College (art. 131 lid 5). -/
@[artikel "131" 5]
structure Collegevoornemen where
  /-- De beslissing gaat over instemming volgens art. 140a Wetboek van Strafvordering: doorlaten, of een burger met een bevoegdheid. -/
  doorlaten : Bool := false
  burger : Option WetboekVanStrafvordering.Opsporingsbevoegdheid := none
  /-- Een ander geval uit het reglement. -/
  anderGevalReglement : Bool := false

/-- Art. 131 lid 5: legt de voorzitter het eerst aan de minister voor? Gelezen: "in ieder geval" bij elke beslissing over instemming die art. 140a vereist. -/
@[artikel "131" 5]
def Collegevoornemen.voorleggenAanMinister (c : Collegevoornemen) : Bool :=
  WetboekVanStrafvordering.art140a_instemmingNodig c.doorlaten c.burger || c.anderGevalReglement

/-- **Over de inzet van een burgerinfiltrant hoort de minister altijd vooraf.** -/
theorem burgerinfiltrant_minister (c : Collegevoornemen) (h : c.burger = some .infiltratie) : c.voorleggenAanMinister = true := by
  simp [Collegevoornemen.voorleggenAanMinister, WetboekVanStrafvordering.art140a_instemmingNodig, h]

/-- Art. 131 lid 4: het reglement van het College behoeft de goedkeuring van de minister, en komt daarna in de Staatscourant. -/
@[artikel "131" 4]
def art131_reglementGeldt (goedgekeurd inStaatscourant : Bool) : Bool := goedgekeurd && inStaatscourant

/-- Art. 132: het College verdeelt het werk; de minister kan alleen de voorzitter iets opdragen. -/
@[artikel "132" 1, artikel "132" 2]
def art132_magOpdragen (doorMinister aanVoorzitter : Bool) : Bool := !doorMinister || aanVoorzitter

/-- Art. 133 lid 1: machtiging aan één procureur-generaal, tenzij de regeling of de aard van de bevoegdheid zich verzet. -/
@[artikel "133" 1]
def art133_machtigingMogelijk (aanProcureurGeneraal verzetZich : Bool) : Bool := aanProcureurGeneraal && !verzetZich

/-! ## De parketten (art. 134) -/

/-- Onderdelen van het openbaar ministerie. -/
@[artikel "134" 1, artikel "134" 2, artikel "134" 3]
inductive Parket where
  | parketGeneraal
  | arrondissement (r : Rechtbank)
  /-- Lid 3: Gelderland en Overijssel samen. -/
  | oostNederland
  | landelijk | functioneel
  /-- Het parket centrale verwerking openbaar ministerie. -/
  | centraleVerwerking
  | ressort
  deriving DecidableEq, Repr

/-- Art. 134 lid 2 en 3: het arrondissementsparket van een arrondissement. -/
@[artikel "134" 2, artikel "134" 3]
def parketVan : Rechtbank → Parket
  | .gelderland | .overijssel => .oostNederland
  | r => .arrondissement r

/-- **Elf arrondissementen, tien parketten.** -/
theorem tienParketten : Rechtbank.alle.length = 11 ∧ (Rechtbank.alle.map parketVan).eraseDups.length = 10 := by decide +kernel

/-- **Het parket Oost-Nederland blijft binnen één ressort**: Gelderland en Overijssel vallen beide onder het hof Arnhem-Leeuwarden. -/
theorem oostNederland_eenRessort (r s : Rechtbank) (h : parketVan r = .oostNederland) (h' : parketVan s = .oostNederland) :
    r.ressort = s.ressort := by
  cases r <;> cases s <;> first | rfl | exact absurd h (by decide) | exact absurd h' (by decide)

/-- Soorten parketten voor de personele bezetting. -/
@[artikel "134" 1]
inductive Parketsoort where
  | parketGeneraal
  /-- Arrondissement, landelijk, functioneel of centrale verwerking. -/
  | officieren
  | ressort
  deriving DecidableEq, Repr

@[inherit_doc Parketsoort, artikel "134" 1]
def Parket.soort : Parket → Parketsoort
  | .parketGeneraal => .parketGeneraal
  | .ressort => .ressort
  | _ => .officieren

/-- Hoe iemand bij een parket hoort: `some true`: er moet zo iemand werken; `some false`: het kan. Vergelijk art. 135 lid 1 en 2, 136 lid 1 en 2, 137 lid 1 en 2,
137a lid 1 en 2, 137b lid 1 en 2 en 138 lid 1 en 2. -/
@[artikel "135" 1, artikel "135" 2, artikel "136" 1, artikel "136" 2, artikel "137" 1, artikel "137" 2, artikel "137a" 1, artikel "137a" 2,
  artikel "137b" 1, artikel "137b" 2, artikel "138" 1, artikel "138" 2]
def Parketsoort.werktEr (p : Parketsoort) (a : Ambt) : Option Bool :=
  match p, a with
  | .parketGeneraal, .procureurGeneraal => some true
  | .parketGeneraal, .landelijkHoofdadvocaatGeneraal => none
  | .parketGeneraal, .officierInOpleiding => some false
  | .parketGeneraal, a => if a.onderdeel == 6 || a.onderdeel == 7 then some false else none
  | .officieren, .hoofdofficier | .officieren, .plvHoofdofficier | .officieren, .officier | .officieren, .plvOfficier
  | .officieren, .officierEnkelvoudigeZittingen | .officieren, .plvOfficierEnkelvoudigeZittingen => some true
  | .officieren, .seniorOfficierA | .officieren, .seniorOfficier | .officieren, .substituutOfficier | .officieren, .officierInOpleiding => some false
  | .officieren, _ => none
  | .ressort, .landelijkHoofdadvocaatGeneraal | .ressort, .hoofdadvocaatGeneraal | .ressort, .advocaatGeneraal | .ressort, .plvAdvocaatGeneraal => some true
  | .ressort, .seniorAdvocaatGeneraal | .ressort, .officierInOpleiding => some false
  | .ressort, _ => none

/-- Rechters, gerechtsauditeurs en het parket bij de Hoge Raad werken bij geen enkel parket van het openbaar ministerie. -/
theorem parket_zonderRechters (p : Parketsoort) (a : Ambt) (h : (p.werktEr a).isSome = true) : 5 ≤ a.onderdeel ∧ a.onderdeel ≠ 8 ∧ a.onderdeel ≠ 9 := by
  cases p <;> cases a <;> first | decide | exact absurd h (by decide)

/-- Een vast aantal waar de wet dat noemt: één hoofd, bij het landelijk parket twee plaatsvervangers, bij het ressortsparket vier hoofdadvocaten-generaal. -/
@[artikel "136" 1, artikel "137" 1, artikel "137a" 1, artikel "137b" 1, artikel "138" 1]
def Parket.aantal (p : Parket) : Ambt → Option Nat
  | .hoofdofficier => if p.soort == .officieren then some 1 else none
  | .plvHoofdofficier => if p == .landelijk then some 2 else if p.soort == .officieren then some 1 else none
  | .landelijkHoofdadvocaatGeneraal => if p == .ressort then some 1 else none
  | .hoofdadvocaatGeneraal => if p == .ressort then some 4 else none
  | _ => none

/-- Wie een ambt bij Eurojust vervult (art. 137 lid 4). -/
@[artikel "137" 4]
inductive Eurojustfunctie where
  | nationaalLid | plaatsvervanger
  deriving DecidableEq, Repr

/-- Art. 137 lid 4: de tweede plaatsvervangend hoofdofficier van het landelijk parket is nationaal lid, een senior officier diens plaatsvervanger. -/
@[artikel "137" 4]
def Eurojustfunctie.ambt : Eurojustfunctie → Ambt
  | .nationaalLid => .plvHoofdofficier
  | .plaatsvervanger => .seniorOfficier

/-- Art. 137 lid 4: het nationaal lid blijft ten minste vier jaar. -/
@[artikel "137" 4]
def eurojust_magEindigen (begin_ dag : Dag) : Bool := decide (Kalender.jarenLater begin_ 4 ≤ dag)

/-! ## Van rechtswege plaatsvervanger (art. 135–138) -/

/-- **Welk ambt heeft iemand van rechtswege bij een ander parket?** Officieren zijn plaatsvervangend officier bij alle andere parketten behalve het
ressortsparket; advocaten-generaal alleen tussen ressortsparket en parket-generaal; procureurs-generaal overal. -/
@[artikel "135" 3, artikel "135" 4, artikel "135" 6, artikel "136" 5, artikel "137" 5, artikel "137a" 4, artikel "137b" 5, artikel "138" 4]
def vanRechtswegeBij (a : Ambt) (eigen ander : Parketsoort) : Option Ambt :=
  match a with
  | .procureurGeneraal =>
    match eigen, ander with
    | .parketGeneraal, .ressort => some .plvAdvocaatGeneraal
    | .parketGeneraal, .officieren => some .plvOfficier
    | _, _ => none
  | a =>
    if (eigen.werktEr a).isNone then none
    else if a.onderdeel == 6 then
      match eigen, ander with
      | .parketGeneraal, .ressort | .ressort, .parketGeneraal => some .plvAdvocaatGeneraal
      | _, _ => none
    else if a.onderdeel == 7 then
      match eigen, ander with
      | .parketGeneraal, .officieren | .officieren, .officieren | .officieren, .parketGeneraal =>
        some (if a.alleenEnkelvoudig then .plvOfficierEnkelvoudigeZittingen else .plvOfficier)
      | _, _ => none
    else none

/-- **In hoger beroep kan een officier zijn zaak niet zelf voortzetten**: alleen procureurs-generaal en advocaten-generaal zijn van rechtswege plaatsvervanger
bij het ressortsparket. -/
theorem ressort_nietVoorOfficieren (a : Ambt) (e : Parketsoort) (h : (vanRechtswegeBij a e .ressort).isSome = true) :
    a.onderdeel = 5 ∨ a.onderdeel = 6 := by
  cases a <;> cases e <;> first | (left; rfl) | (right; rfl) | exact absurd h (by decide)

/-- **De plaatsvervanging geeft nooit meer bevoegdheid**: wie alleen enkelvoudige zittingen doet, doet dat overal. -/
theorem plaatsvervanger_zelfdeGrens (a b : Ambt) (e p : Parketsoort) (h : vanRechtswegeBij a e p = some b) (ha : a.alleenEnkelvoudig = true) :
    b.alleenEnkelvoudig = true := by
  cases a <;> simp [Ambt.alleenEnkelvoudig] at ha <;> cases e <;> cases p <;> cases b <;> first | rfl | exact absurd h (by decide)

/-! ## Leiding (art. 130 lid 2 en 6, 133 lid 3, 135 lid 5, 136 lid 3–4, 137 lid 3, 137a lid 3, 137b lid 3–4, 138 lid 3, 139 en 139a) -/

/-- Wie een parket leidt. -/
@[artikel "130" 2, artikel "135" 5, artikel "136" 3, artikel "137" 3, artikel "137a" 3, artikel "137b" 3, artikel "138" 3]
inductive Parkethoofd where
  | college
  | ambt (a : Ambt)
  deriving DecidableEq, Repr

/-- Het hoofd van een parket. -/
@[artikel "135" 5, artikel "136" 3, artikel "137" 3, artikel "137a" 3, artikel "137b" 3, artikel "138" 3]
def Parket.hoofd (p : Parket) : Parkethoofd :=
  match p.soort with
  | .parketGeneraal => .college
  | .officieren => .ambt .hoofdofficier
  | .ressort => .ambt .landelijkHoofdadvocaatGeneraal

/-- Wie het hoofd bij afwezigheid vervangt. Bij het landelijk parket is dat de eerste plaatsvervanger, niet die bij Eurojust. Bij het ressortsparket zegt de wet niet
welke van de vier hoofdadvocaten-generaal invalt. -/
@[artikel "136" 4, artikel "137" 3, artikel "137a" 3, artikel "137b" 4, artikel "138" 3]
def Parket.vervangerHoofd (p : Parket) : Option Ambt :=
  match p.soort with
  | .parketGeneraal => none
  | .officieren => some .plvHoofdofficier
  | .ressort => some .hoofdadvocaatGeneraal

/-- Een trede in de leiding van het openbaar ministerie. -/
@[artikel "127", artikel "139" 1, artikel "139" 2, artikel "139" 3]
inductive Trede where
  | minister | college
  | parkethoofd (p : Parket)
  | medewerker (p : Parket)
  deriving DecidableEq, Repr

/-- Art. 127 en 139: aan wie is deze trede ondergeschikt? Bij het parket-generaal direct aan het College. -/
@[artikel "127", artikel "130" 2, artikel "139" 1, artikel "139" 2, artikel "139" 3]
def Trede.boven : Trede → Option Trede
  | .minister => none
  | .college => some .minister
  | .parkethoofd _ => some .college
  | .medewerker p => some (if p == .parketGeneraal then .college else .parkethoofd p)

/-- Kan `a` een algemene of bijzondere aanwijzing geven aan `b`? Een hoofd alleen binnen zijn eigen parket, het College en de minister aan het hele openbaar
ministerie. -/
@[artikel "127", artikel "130" 6, artikel "133" 3, artikel "136" 3, artikel "137" 3, artikel "137a" 3, artikel "137b" 3, artikel "138" 3]
def Trede.kanAanwijzen : Trede → Trede → Bool
  | .minister, b => b != .minister
  | .college, .parkethoofd _ | .college, .medewerker _ => true
  | .parkethoofd p, .medewerker q => p == q
  | _, _ => false

/-- **Aanwijzingen gaan altijd naar beneden**, en wie direct boven iemand staat, kan hem altijd aanwijzingen geven. -/
theorem aanwijzing_vanBoven (t b : Trede) (h : t.boven = some b) (hp : t ≠ .medewerker .parketGeneraal) :
    b.kanAanwijzen t = true ∧ t.kanAanwijzen b = false := by
  cases t with
  | minister => simp [Trede.boven] at h
  | college => simp only [Trede.boven, Option.some.injEq] at h; subst h; decide
  | parkethoofd p => simp only [Trede.boven, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | medewerker p =>
    have : (p == Parket.parketGeneraal) = false := by
      cases p <;> first | rfl | exact absurd rfl hp
    simp only [Trede.boven, this, Option.some.injEq] at h
    subst h
    exact ⟨by simp [Trede.kanAanwijzen], rfl⟩

/-- De hoofdofficier van het ene parket kan een officier van het andere niets opdragen. -/
example : Trede.kanAanwijzen (.parkethoofd .functioneel) (.medewerker .landelijk) = false := by decide

/-- Art. 139a: bij welke parketten het College gezamenlijke bedrijfsvoering kan opdragen: alleen arrondissementsparketten. -/
@[artikel "139a"]
def Parket.gezamenlijkeBedrijfsvoering : Parket → Bool
  | .arrondissement _ | .oostNederland => true
  | _ => false

/-- **Oost-Nederland is wettelijk één parket, andere parketten blijven bij samenwerking zelfstandig**: daar deelt men alleen organisatie en bedrijfsvoering, onder één
hoofdofficier. Over vervolging gaat elk hoofd zelf. -/
@[artikel "139a"]
def art139a_mogelijk (organisatieOfBedrijfsvoering : Bool) (parketten : List Parket) : Bool :=
  organisatieOfBedrijfsvoering && parketten.all Parket.gezamenlijkeBedrijfsvoering

/-- Art. 142: de minister kan iemand van onderdeel 5° tot en met 7° een ander ambt bij het openbaar ministerie laten waarnemen; instemming vergt de wet niet. -/
@[artikel "142"]
def art142_waarneming (a : Ambt) (anderAmbtBijOM : Bool) : Bool := anderAmbtBijOM && decide (5 ≤ a.onderdeel) && decide (a.onderdeel ≤ 7)

end Wetgeving.WetOpDeRechterlijkeOrganisatie
