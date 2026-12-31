import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OvergangVorderingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Nakoming

/-!
# Burgerlijk Wetboek Boek 6: schuldoverneming, contractsoverneming, afstand en vermenging (art. 6:155–6:161)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Schuldoverneming (art. 6:155–6:158) -/

/-- Een toestemming die de schuldeiser bij voorbaat gaf (art. 6:156). -/
@[artikel "6:156" 1, artikel "6:156" 2]
structure ToestemmingVooraf where
  op : Dag
  /-- Hij behield zich voor haar te herroepen. -/
  herroepingVoorbehouden : Bool := false
  herroepenOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 6:156 lid 2: geldt zij nog op dag `d`? Herroepen kan alleen met een voorbehoud bij de toestemming. -/
@[artikel "6:156" 2]
def ToestemmingVooraf.geldt (t : ToestemmingVooraf) (d : Dag) : Bool := decide (t.op ≤ d) && !(t.herroepingVoorbehouden && t.herroepenOp.any (· ≤ d))

/-- De overneming van een schuld door een derde. -/
@[artikel "6:155", artikel "6:156" 1]
structure Schuldoverneming where
  /-- De dag waarop schuldenaar en derde het eens werden. -/
  overeengekomenOp : Dag
  /-- De dag waarop partijen de schuldeiser ervan kennis gaven, en of dat schriftelijk was. -/
  kennisgeving : Option (Dag × Bool) := none
  /-- Art. 6:155: de dag waarop de schuldeiser instemde. -/
  toestemmingOp : Option Dag := none
  vooraf : Option ToestemmingVooraf := none
  deriving DecidableEq, Repr

/-- Art. 6:155 en 6:156: vanaf welke dag de overneming tegenover de schuldeiser werkt. Met toestemming vooraf is een schriftelijke kennisgeving genoeg. Anders telt alleen een toestemming die na de kennisgeving is gegeven. -/
@[artikel "6:155", artikel "6:156" 1]
def Schuldoverneming.werktVanaf (s : Schuldoverneming) : Option Dag := s.kennisgeving.bind fun (k, schriftelijk) =>
  let dag := max s.overeengekomenOp k
  if schriftelijk && s.vooraf.any (·.geldt dag) then some dag else s.toestemmingOp.bind fun t => if k ≤ t then some (max t s.overeengekomenOp) else none

/-- **De schuldeiser hoeft niet te accepteren dat een ander zijn schuldenaar wordt.** Zonder toestemming werkt de afspraak alleen tussen de oude en de nieuwe schuldenaar. -/
theorem art6_155_toestemming (s : Schuldoverneming) (h1 : s.toestemmingOp = none) (h2 : s.vooraf = none) : s.werktVanaf = none := by
  cases hk : s.kennisgeving <;> simp [Schuldoverneming.werktVanaf, hk, h1, h2]

/-- **Toestemming vooraf bindt de schuldeiser, ook als hij zich bedenkt**, tenzij hij zich dat voorbehield. Een mondelinge kennisgeving is dan niet genoeg. -/
theorem art6_156_vooraf : let s : Schuldoverneming := { overeengekomenOp := 10, kennisgeving := some (12, true), vooraf := some { op := 1, herroepenOp := some 5 } }
    s.werktVanaf = some 12 ∧ ({ s with vooraf := some { op := 1, herroepingVoorbehouden := true, herroepenOp := some 5 } } : Schuldoverneming).werktVanaf = none ∧
    ({ s with kennisgeving := some (12, false) } : Schuldoverneming).werktVanaf = none := by decide

/-- Zekerheden en voorrechten bij een schuld die overgaat (art. 6:157 lid 2 en 3). -/
@[artikel "6:157" 2, artikel "6:157" 3]
inductive ZekerheidBijSchuld where
  /-- Pand of hypotheek. `vanPartij`: op een goed van de oude of de nieuwe schuldenaar; `vooraf`: de gever stemde tevoren in met handhaving. -/
  | pandOfHypotheek (vanPartij vooraf : Bool)
  | borgtocht (vooraf : Bool)
  /-- Een voorrecht op een bepaald goed. `ookTegenDerden`: de schuldeiser heeft er ook een verhaalsrecht jegens derden op; `metOnderneming`: de overneming voert de overdracht uit van een onderneming waar dat goed bij hoort. -/
  | voorrechtOpGoed (ookTegenDerden metOnderneming : Bool)
  /-- Een voorrecht op het hele vermogen; het geldt voortaan op dat van de nieuwe schuldenaar. -/
  | voorrechtOpVermogen
  deriving DecidableEq, Repr

/-- Art. 6:157 lid 2 en 3: blijft de zekerheid na de overgang bestaan? -/
@[artikel "6:157" 2, artikel "6:157" 3]
def ZekerheidBijSchuld.blijft : ZekerheidBijSchuld → Bool
  | .pandOfHypotheek v t => v || t
  | .borgtocht t => t
  | .voorrechtOpGoed d o => d || o
  | .voorrechtOpVermogen => true

/-- **Een borg staat niet ongevraagd in voor een nieuwe schuldenaar.** Hetzelfde geldt voor de ouder die zijn huis verbond, niet voor een hypotheek op het huis van de oude schuldenaar zelf. Bij overgang van de vordering blijft de borg wel gebonden. -/
theorem art6_157_borg (t : Bool) (d : Dag) : (ZekerheidBijSchuld.borgtocht t).blijft = t ∧ (ZekerheidBijSchuld.pandOfHypotheek false t).blijft = t ∧ (ZekerheidBijSchuld.pandOfHypotheek true t).blijft = true ∧ Nevenrecht.borgtocht.gaatMee d = true := by
  cases t <;> simp [ZekerheidBijSchuld.blijft, Nevenrecht.gaatMee]

/-- Oude of nieuwe schuldenaar. -/
@[artikel "6:157" 1, artikel "6:157" 4]
inductive Schuldenaarswissel where
  | oude | nieuwe
  deriving DecidableEq, Repr

/-- Art. 6:157 lid 1 en 4: tegen wie een nevenrecht na de overgang wordt uitgeoefend. Rente, boete en dwangsom die al opeisbaar of verbeurd waren, blijven bij de oude schuldenaar. De tekst van lid 4 schrijft "bedongen rechten"; gelezen als "bedongen
renten", zoals in art. 6:142 lid 2. -/
@[artikel "6:157" 1, artikel "6:157" 4]
def Nevenrecht.schuldigNaOverneming (n : Nevenrecht) (overgang : Dag) : Schuldenaarswissel := if n.gaatMee overgang then .nieuwe else .oude

/-- **Dezelfde grens aan beide kanten.** De oude schuldenaar houdt precies de rente en boetes waarvan ook de oude schuldeiser ze bij een cessie zou houden. -/
theorem art6_157_lid4_spiegel (n : Nevenrecht) (d : Dag) : n.schuldigNaOverneming d = .oude ↔ n.gaatMee d = false := by
  cases h : n.gaatMee d <;> simp [Nevenrecht.schuldigNaOverneming, h]

/-- Art. 6:158: kan de schuldeiser de schuld weer op de vorige schuldenaar doen overgaan? `aanBeiden`: hij geeft aan de oude en de nieuwe kennis. `termijnTot`: een van hen stelde hem een redelijke termijn. -/
@[artikel "6:158"]
def art6_158_terug (titel : Geldigheid) (vernietigdOfOntbonden aanBeiden : Bool) (termijnTot : Option Dag) (op : Dag) : Bool := (titel == .nietig || vernietigdOfOntbonden) && aanBeiden && termijnTot.all (op ≤ ·)

/-- **Gaat de afspraak tussen de twee schuldenaren later onderuit, dan kiest de schuldeiser.** Een afspraak die alleen vernietigbaar is, geeft hem die keuze nog niet. -/
theorem art6_158_keuze (u op : Dag) (h : u < op) : art6_158_terug .nietig false true none op = true ∧ art6_158_terug .vernietigbaar false true none op = false ∧ art6_158_terug .vernietigbaar true true none op = true ∧
    art6_158_terug .nietig false true (some u) op = false := by simp [art6_158_terug, Nat.not_le.2 h]

/-! ## Contractsoverneming (art. 6:159) -/

/-- De overdracht van een hele rechtsverhouding uit overeenkomst. -/
@[artikel "6:159" 1, artikel "6:159" 3]
structure Contractsoverneming where
  /-- De dag van de akte tussen de vertrekkende partij en de derde; `none`: er is geen akte. -/
  akteOp : Option Dag
  /-- De dag waarop de wederpartij meewerkte. -/
  medewerkingOp : Option Dag := none
  /-- Lid 3 met art. 6:156: medewerking bij voorbaat, bijvoorbeeld in algemene voorwaarden, en de schriftelijke kennisgeving. -/
  vooraf : Option ToestemmingVooraf := none
  schriftelijkeKennisgevingOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 6:159 lid 1 en 3: de dag waarop het contract overgaat. -/
@[artikel "6:159" 1, artikel "6:159" 3]
def Contractsoverneming.overgegaanOp (c : Contractsoverneming) : Option Dag := c.akteOp.bind fun a =>
  let viaVooraf := c.schriftelijkeKennisgevingOp.bind fun k => if c.vooraf.any (·.geldt (max a k)) then some (max a k) else none
  eerste viaVooraf (c.medewerkingOp.map (max a))

/-- Een recht of verplichting uit het contract. -/
@[artikel "6:159" 2]
structure Contractpost where
  bijkomstig : Bool := false
  /-- De dag waarop zij opeisbaar werd. -/
  opeisbaarOp : Option Dag := none
  /-- Partijen bepaalden dat deze post niet overgaat. -/
  uitgezonderd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:159 lid 2: gaat de post over? Alles gaat over; alleen voor bijkomstige of al opeisbare posten is een andere afspraak mogelijk. -/
@[artikel "6:159" 2]
def Contractpost.gaatOver (p : Contractpost) (overgang : Dag) : Bool := !(p.uitgezonderd && (p.bijkomstig || p.opeisbaarOp.any (· ≤ overgang)))

/-- **Wie een contract overneemt, neemt ook de oude achterstand over**, tenzij dat is uitgesloten. Dat is anders dan bij schuldoverneming, waar de verschenen rente bij de oude schuldenaar blijft; art. 6:159 lid 3 noemt art. 6:157 lid 4 dan ook niet. -/
theorem art6_159_achterstand (o d : Dag) (h : o ≤ d) : ({ opeisbaarOp := some o } : Contractpost).gaatOver d = true ∧ ({ opeisbaarOp := some o, uitgezonderd := true } : Contractpost).gaatOver d = false ∧
    ({ uitgezonderd := true } : Contractpost).gaatOver d = true ∧ (Nevenrecht.bedongenRente o).schuldigNaOverneming d = .oude := by
  have h' : ¬ d < o := Nat.not_lt.2 h
  simp [Contractpost.gaatOver, Nevenrecht.schuldigNaOverneming, Nevenrecht.gaatMee, h, h']

/-- **Een contract overnemen zonder akte lukt niet, ook niet als iedereen het ermee eens is.** Voor een enkele schuld is geen akte nodig. -/
theorem art6_159_akte (d : Dag) : ({ akteOp := none, medewerkingOp := some d } : Contractsoverneming).overgegaanOp = none ∧ ({ akteOp := some d, medewerkingOp := some d } : Contractsoverneming).overgegaanOp = some d ∧
    ({ overeengekomenOp := d, kennisgeving := some (d, false), toestemmingOp := some d } : Schuldoverneming).werktVanaf = some d := by
  simp [Contractsoverneming.overgegaanOp, Schuldoverneming.werktVanaf, eerste]

/-! ## Afstand en vermenging (art. 6:160 en 6:161) -/

/-- Hoe een schuldeiser zijn vorderingsrecht opgeeft (art. 6:160). -/
@[artikel "6:160" 1, artikel "6:160" 2]
inductive Kwijtschelding where
  /-- Lid 1: een overeenkomst met de schuldenaar. -/
  | overeenkomst
  /-- Lid 2: een aanbod aan de schuldenaar. -/
  | aanbod (omNiet kennisgenomen onverwijldAfgewezen uitdrukkelijkAanvaard : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:160 lid 1 en 2: gaat de verbintenis teniet? Een aanbod om niet geldt als aanvaard als de schuldenaar het kent en niet onverwijld afwijst. -/
@[artikel "6:160" 1, artikel "6:160" 2]
def Kwijtschelding.gaatTeniet : Kwijtschelding → Bool
  | .overeenkomst => true
  | .aanbod omNiet kennis af ja => (ja && !af) || (omNiet && kennis && !af)

/-- **Zwijgen is genoeg om een kwijtschelding te krijgen, maar niet als er iets tegenover staat.** Zonder afwijzing geldt hetzelfde als bij omzetting van een natuurlijke verbintenis (art. 6:5 lid 2). -/
theorem art6_160_zwijgen (k a : Bool) : (Kwijtschelding.aanbod true k a false).gaatTeniet = (AfdwingbaarheidVerbintenis.natuurlijk.naOmzettingsaanbod false true k a).2 ∧ (Kwijtschelding.aanbod false true false false).gaatTeniet = false := by
  cases k <;> cases a <;> decide

/-- Art. 6:160 lid 3: na afstand gelden art. 6:48 lid 1 en 2 en art. 6:49 lid 1–3 overeenkomstig: recht op een kwitantie en op teruggave van het bewijsstuk of het toonderpapier. -/
@[artikel "6:160" 3]
def Kwijtschelding.kwitantie (a : Kwijtschelding) (afwijking bestaatBewijsstuk belangBijBehoud aantekening : Bool) : Bool × Bool :=
  let k := art6_48_kwitantie afwijking false bestaatBewijsstuk belangBijBehoud aantekening
  if a.gaatTeniet then (k.1, k.2.1) else (false, false)

/-- **Ook wie zijn schuld kwijtgescholden krijgt, heeft recht op bewijs daarvan en op zijn schuldbekentenis.** -/
theorem art6_160_lid3_bewijs : Kwijtschelding.overeenkomst.kwitantie false true false false = (true, true) ∧ (Kwijtschelding.aanbod true true true false).kwitantie false true false false = (false, false) := by decide

/-- Schuldeiser en schuldenaar worden één persoon (art. 6:161). -/
@[artikel "6:161" 1, artikel "6:161" 2]
structure Vermenging where
  /-- Lid 2 onder a: vordering en schuld vallen in van elkaar gescheiden vermogens. -/
  gescheidenVermogens : Bool := false
  /-- Lid 2 onder b: door overdracht van toonder- of orderpapier volgens art. 3:93. -/
  papierVolgensArt3_93 : Bool := false
  /-- Lid 2 onder c: gevolg van een rechtshandeling onder ontbindende voorwaarde die nog vervuld kan worden. -/
  ontbindendeVoorwaardeOpen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:161 lid 1 en 2: gaat de verbintenis door vermenging teniet? -/
@[artikel "6:161" 1, artikel "6:161" 2]
def Vermenging.gaatTeniet (v : Vermenging) : Bool := !v.gescheidenVermogens && !v.papierVolgensArt3_93 && !v.ontbindendeVoorwaardeOpen

/-- Art. 6:161 lid 3: kan een derde met een recht op de vordering dat nog uitoefenen? Vermenging laat zijn recht onverlet. -/
@[artikel "6:161" 3]
def Vermenging.rechtVanDerdeBlijft (_ : Vermenging) (hadRechtOpVordering : Bool) : Bool := hadRechtOpVordering

/-- **Erft een kind de vordering van zijn ouder op hemzelf, dan is de schuld weg, maar de pandhouder houdt zijn recht**, net als bij vermenging van een beperkt recht (art. 3:81 lid 3). -/
theorem art6_161_pandhouder (v : Vermenging) : ({} : Vermenging).gaatTeniet = true ∧ v.rechtVanDerdeBlijft true = !Tenietgaan.vermenging.werktTegenover .rechtOpBeperktRecht := ⟨rfl, rfl⟩

/-- **Wie zijn eigen wissel terugkoopt, kan hem opnieuw in omloop brengen**: dan is er geen vermenging. Bij een gewone vordering wel. -/
theorem art6_161_eigenWissel : (Vermenging.mk false ({ goed := .vordering .aanOrder, levering := .papierMetEndossement } : Overdracht).volgensArt3_93 false).gaatTeniet = false ∧
    (Vermenging.mk false ({ goed := .vordering .opNaam, levering := .akteEnMededeling } : Overdracht).volgensArt3_93 false).gaatTeniet = true := by decide

/-- **Gescheiden vermogens houden vordering en schuld uit elkaar**, zowel bij vermenging als bij verrekening (art. 6:127 lid 3). -/
theorem art6_161_gescheiden (v : Vermenging) (t : Tegenvordering) (h : v.gescheidenVermogens = true) (ht : t.gescheidenVermogens = true) : v.gaatTeniet = false ∧ t.magVerrekenen = false := by
  simp [Vermenging.gaatTeniet, Tegenvordering.magVerrekenen, h, ht]

/-- **Een aanbod kan ook uitdrukkelijk worden aangenomen, met of zonder tegenprestatie.** -/
theorem art6_160_aanvaard (o k : Bool) : (Kwijtschelding.aanbod o k false true).gaatTeniet = true ∧ (Kwijtschelding.aanbod o k true false).gaatTeniet = false := by cases o <;> cases k <;> decide

/-- **Toestemming vooraf telt vanaf de dag dat zij is gegeven tot de dag van een voorbehouden herroeping.** -/
theorem art6_156_dagen (d h : Dag) (hd : d < h) : ({ op := d } : ToestemmingVooraf).geldt d = true ∧ (ToestemmingVooraf.mk d true (some h)).geldt h = false ∧ (ToestemmingVooraf.mk d true (some h)).geldt d = true := by
  simp [ToestemmingVooraf.geldt, Nat.not_le.2 hd]

/-- **Een voorrecht op een bepaald goed overleeft de overneming op twee manieren**: het werkt ook tegen derden, of het goed gaat met de onderneming mee. -/
theorem art6_157_lid3_voorrecht (a b : Bool) : (ZekerheidBijSchuld.voorrechtOpGoed a b).blijft = false ↔ a = false ∧ b = false := by cases a <;> cases b <;> decide

end Wetgeving.BurgerlijkWetboek
