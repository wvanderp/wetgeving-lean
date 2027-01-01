import Wetgeving.Rijk.Arbeidsomstandighedenwet.H01.Begrippen

/-!
# Arbeidsomstandighedenwet, art. 3–5, 8, 10 en 11: het beleid en de plichten over en weer

Bron: BWBR0010346, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0010346/2026-07-01>

Wat "redelijkerwijs kan worden gevergd" is een oordeel en dus invoer.
-/

namespace Wetgeving.Arbeidsomstandighedenwet

/-! ## De volgorde van maatregelen (art. 3 lid 1 onder b) -/

/-- Een maatregel tegen een gevaar, van goed naar minder goed (art. 3 lid 1 onder b). -/
@[artikel "3" 1]
inductive Maatregel where
  /-- Het gevaar bij de bron wegnemen. Wordt het alleen beperkt, dan is wat overblijft een eigen gevaar, met een eigen maatregel. -/
  | bron
  /-- Bescherming voor iedereen tegelijk, zoals een hek of afzuiging. -/
  | collectief
  /-- Gericht op één werknemer, zoals korter werken op een gevaarlijke plek. -/
  | individueel
  /-- Helm, masker of gehoorbescherming. -/
  | beschermingsmiddel
  deriving DecidableEq, Repr

/-- Art. 3 lid 1 onder b: de maatregel die de werkgever moet kiezen: de eerste in de volgorde die redelijkerwijs kan worden gevergd. Is geen van de eerste drie te vergen, dan blijven
persoonlijke beschermingsmiddelen over. -/
@[artikel "3" 1]
def Maatregel.vereist (tevergen : Maatregel → Bool) : Maatregel :=
  if tevergen .bron then .bron else if tevergen .collectief then .collectief else if tevergen .individueel then .individueel else .beschermingsmiddel

/-- **Oordopjes zijn het laatste redmiddel.** Kan de werkgever de machine stiller maken of afschermen, dan mag hij niet volstaan met gehoorbescherming. -/
theorem beschermingsmiddel_laatst (t : Maatregel → Bool) : Maatregel.vereist t = .beschermingsmiddel ↔
    t .bron = false ∧ t .collectief = false ∧ t .individueel = false := by
  unfold Maatregel.vereist
  cases t .bron <;> cases t .collectief <;> cases t .individueel <;> simp

/-- Iedereen tegelijk beschermen gaat voor: een maatregel voor één werknemer is pas goed als een collectieve niet kan worden gevergd. -/
theorem collectief_voorrang (t : Maatregel → Bool) (h : Maatregel.vereist t = .individueel) : t .collectief = false := by
  unfold Maatregel.vereist at h
  cases hb : t .bron <;> cases hc : t .collectief <;> simp_all

/-- De plaats in de volgorde van art. 3 lid 1 onder b: 0 is de beste. -/
@[artikel "3" 1]
def Maatregel.rang : Maatregel → Nat
  | .bron => 0 | .collectief => 1 | .individueel => 2 | .beschermingsmiddel => 3

/-- Art. 3 lid 1 onder b: is deze maatregel goed genoeg? Zij moet doeltreffend zijn, en mag beter zijn dan wat kan worden gevergd, maar niet slechter. `tevergen .bron`: het gevaar kan bij de bron worden weggenomen. -/
@[artikel "3" 1]
def Maatregel.goedGenoeg (m : Maatregel) (tevergen : Maatregel → Bool) (doeltreffend : Bool) : Bool := doeltreffend && decide (m.rang ≤ (Maatregel.vereist tevergen).rang)

/-- **Meer doen dan moet, mag, als het maar werkt.** Het gevaar bij de bron wegnemen is altijd goed, ook als dat niet kon worden gevergd; afzuiging is goed waar alleen maskers konden worden gevergd. Andersom niet, en afzuiging die niet werkt ook niet. -/
theorem betereMaatregel_goed (t : Maatregel → Bool) (m : Maatregel) : Maatregel.bron.goedGenoeg t true = true ∧ (Maatregel.vereist t).goedGenoeg t true = true ∧ Maatregel.collectief.goedGenoeg (fun _ => false) true = true ∧
    Maatregel.beschermingsmiddel.goedGenoeg (· == .collectief) true = false ∧ Maatregel.individueel.goedGenoeg (· == .collectief) true = false ∧ (Maatregel.collectief.goedGenoeg t true = false ↔ t .bron = true) ∧ m.goedGenoeg t false = false := by
  refine ⟨by simp [Maatregel.goedGenoeg, Maatregel.rang], by simp [Maatregel.goedGenoeg], by decide, by decide, by decide, ?_, rfl⟩
  unfold Maatregel.goedGenoeg Maatregel.vereist
  cases t .bron <;> cases t .collectief <;> cases t .individueel <;> decide

/-- Een gevaar en wat de werkgever ertegen deed (art. 3 lid 1 onder b). Meer dan een maatregel tegen hetzelfde gevaar past niet in dit model. -/
@[artikel "3" 1]
structure Gevaarsaanpak where
  /-- Welke maatregelen kunnen worden gevergd. -/
  tevergen : Maatregel → Bool
  maatregel : Maatregel
  /-- De maatregel is "doeltreffend"; een persoonlijk beschermingsmiddel moet "doeltreffend en passend" zijn, dus een masker dat deze werknemer niet past, telt hier niet (oordeel). -/
  doeltreffend : Bool := true

/-- Art. 3 lid 1 onder b: voldoet de aanpak van dit gevaar? -/
@[artikel "3" 1]
def Gevaarsaanpak.voldoet (g : Gevaarsaanpak) : Bool := g.maatregel.goedGenoeg g.tevergen g.doeltreffend

/-! ## Het arbobeleid (art. 3) -/

/-- Het beleid van een werkgever (art. 3). -/
@[artikel "3" 1, artikel "3" 2, artikel "3" 3, artikel "3" 4]
structure Arbobeleid where
  /-- Lid 1 onder a: de arbeid schaadt niet, voor zover dat kan worden gevergd (oordeel). -/
  organisatieVeilig : Bool
  /-- Lid 1 onder b: elk gevaar, ook wat er van een gevaar overblijft nadat het bij de bron is beperkt. -/
  gevaren : List Gevaarsaanpak
  /-- Lid 1 onder c en d: aangepast aan de persoon, en monotoon werk vermeden of beperkt (oordeel). -/
  aangepastWerk : Bool
  /-- Lid 1 onder e: eerste hulp, brandbestrijding en evacuatie geregeld, met verbinding naar hulpdiensten. -/
  hulpverlening : Bool
  /-- Lid 1 onder f: elke werknemer kan bij ernstig en onmiddellijk gevaar zelf passende maatregelen nemen. -/
  zelfHandelen : Bool
  /-- Lid 2: beleid tegen psychosociale arbeidsbelasting; de factoren waarop het zich richt. -/
  psychosociaal : List Belastingfactor
  /-- Lid 3. -/
  verantwoordelijkhedenVerdeeld : Bool
  /-- Lid 4: regelmatig getoetst en aangepast aan de ervaring. -/
  getoetst : Bool

/-- Art. 3: het beleid voldoet. `spelend`: de factoren van psychosociale belasting die in dit bedrijf spelen. -/
@[artikel "3" 1, artikel "3" 2, artikel "3" 3, artikel "3" 4]
def Arbobeleid.voldoet (a : Arbobeleid) (spelend : List Belastingfactor) : Bool :=
  a.organisatieVeilig && a.gevaren.all (·.voldoet) && a.aangepastWerk && a.hulpverlening && a.zelfHandelen &&
    (spelend.filter (·.psychosociaal)).all a.psychosociaal.contains && a.verantwoordelijkhedenVerdeeld && a.getoetst

/-- **Wordt er gepest en zwijgt het beleid daarover, dan voldoet de werkgever niet**, hoe veilig zijn machines ook zijn. -/
theorem pesten_beleidNodig (a : Arbobeleid) (s : List Belastingfactor) (hs : .pesten ∈ s) (h : a.psychosociaal.contains .pesten = false) : a.voldoet s = false := by
  have : (s.filter (·.psychosociaal)).all a.psychosociaal.contains = false :=
    List.all_eq_false.2 ⟨.pesten, List.mem_filter.2 ⟨hs, rfl⟩, by rw [h]; decide⟩
  simp [Arbobeleid.voldoet, this]

/-- Een bedrijf dat alleen maskers uitdeelt waar afzuiging kan worden gevergd, heeft geen goed beleid. -/
theorem maskers_ipvAfzuiging (a : Arbobeleid) (s : List Belastingfactor) (t : Maatregel → Bool) (d : Bool) (ht : t .collectief = true) (h : ⟨t, .beschermingsmiddel, d⟩ ∈ a.gevaren) :
    a.voldoet s = false := by
  have hm : (Gevaarsaanpak.mk t .beschermingsmiddel d).voldoet = false := by
    cases d
    · rfl
    unfold Gevaarsaanpak.voldoet Maatregel.goedGenoeg
    simp only
    cases hv : Maatregel.vereist t <;> first | rfl | exact absurd ((beschermingsmiddel_laatst t).1 hv).2.1 (by simp [ht])
  have : a.gevaren.all (·.voldoet) = false := List.all_eq_false.2 ⟨_, h, by simp [hm]⟩
  simp [Arbobeleid.voldoet, this]

/-- **Een beleid dat meer doet dan moet, voldoet ook**: afzuiging waar alleen maskers konden worden gevergd. Werkt die afzuiging niet, dan voldoet het niet. -/
theorem beleid_beterDanNodig : let b (l : List Gevaarsaanpak) := (Arbobeleid.mk true l true true true [] true true).voldoet []
    b [⟨fun _ => false, .collectief, true⟩] = true ∧ b [⟨(· == .collectief), .individueel, true⟩] = false ∧ b [⟨fun _ => false, .collectief, false⟩] = false := by decide

/-- **Een gevaar half wegnemen is niet genoeg.** Een stillere machine maakt nog steeds lawaai: tegen wat overblijft, moet de werkgever ook iets doen, en een scherm gaat dan voor oordopjes. -/
theorem restgevaar_eigenMaatregel : let b (rest : List Gevaarsaanpak) := (Arbobeleid.mk true (⟨(· == .bron), .bron, true⟩ :: rest) true true true [] true true).voldoet []
    b [] = true ∧ b [⟨(· == .collectief), .beschermingsmiddel, true⟩] = false ∧ b [⟨(· == .collectief), .collectief, true⟩] = true ∧ b [⟨fun _ => false, .beschermingsmiddel, false⟩] = false := by decide

/-! ## Aanpassen bij ziekte (art. 4) -/

/-- Wie de werkplek van een zieke moet aanpassen (art. 4). -/
@[artikel "4" 1, artikel "4" 2]
inductive Aanpassingsrelatie where
  /-- Lid 1. -/
  | werkgever (v : Werkverhouding)
  /-- Lid 2: eigenrisicodrager voor een vroegere werknemer die ziekengeld krijgt; `binnenPeriode`: hij moet dat ziekengeld nog betalen. -/
  | eigenrisicodrager (binnenPeriode : Bool)
  deriving DecidableEq, Repr

vereist BurgerlijkWetboek art "7:658a" voor Aanpassingsrelatie omdat "art. 4 lid 1: de taak om een zieke werknemer weer aan het werk te helpen"
vereist Ziektewet art "76e" voor Aanpassingsrelatie omdat "art. 4 lid 1: dezelfde taak bij een publiekrechtelijke aanstelling"
vereist Ziektewet art "1" lid 1 voor Aanpassingsrelatie omdat "art. 4 lid 2: de eigenrisicodrager"
vereist Ziektewet art "29" lid 2 voor Aanpassingsrelatie omdat "art. 4 lid 2: voor welke personen hij ziekengeld betaalt"

/-- Art. 4 lid 1 en 2: moet hij werkplek, werkmethode en arbeidsinhoud aan de zieke aanpassen? Lid 1 geldt alleen voor de werkgever "in onderdeel a" van art. 1 lid 1: die van de
arbeidsovereenkomst of aanstelling. -/
@[artikel "4" 1, artikel "4" 2]
def Aanpassingsrelatie.aanpassen (ziekVoorEigenWerk : Bool) : Aanpassingsrelatie → Bool
  | .werkgever (.arbeidsovereenkomst uitgeleend) => ziekVoorEigenWerk && !uitgeleend
  | .werkgever _ => false
  | .eigenrisicodrager binnenPeriode => ziekVoorEigenWerk && binnenPeriode

/-- **Een zieke uitzendkracht valt tussen twee stoelen.** De inlener is voor deze wet zijn werkgever, maar niet die "in onderdeel a"; en wie hem uitleent, is volgens dat onderdeel juist
geen werkgever. -/
theorem uitzendkracht_geenAanpassing (z : Bool) : art1_werknemer .ingeleend = true ∧ (Aanpassingsrelatie.werkgever .ingeleend).aanpassen z = false ∧
    (Aanpassingsrelatie.werkgever (.arbeidsovereenkomst true)).aanpassen z = false := by cases z <;> decide

/-! ## Risico-inventarisatie en -evaluatie (art. 5) -/

/-- De risico-inventarisatie en -evaluatie (RI&E, art. 5). -/
@[artikel "5" 1, artikel "5" 2, artikel "5" 3, artikel "5" 4, artikel "5" 6]
structure Risicoinventarisatie where
  schriftelijk : Bool
  /-- Lid 1: gevaren, maatregelen en risico's, ook voor bijzondere groepen werknemers. -/
  risicosBeschreven : Bool
  bijzondereGroepen : Bool
  /-- Lid 2: hoe werknemers bij een deskundige of de arbodienst komen. -/
  toegangDeskundige : Bool
  /-- Lid 3: een plan van aanpak met maatregelen. -/
  planVanAanpak : Bool
  /-- Lid 3: met termijnen. -/
  termijnenInPlan : Bool
  /-- Lid 4: aangepast na nieuwe ervaring, werkwijze of stand van de wetenschap. -/
  actueel : Bool
  /-- Lid 6: iedere werknemer kan haar lezen. -/
  inzageWerknemers : Bool
  /-- Art. 13 lid 9: hoe de eigen deskundige bijstand op peil is. -/
  bijstandBeschreven : Bool := true
  deriving DecidableEq, Repr

/-- Art. 5 en 13 lid 9: de inventarisatie voldoet. -/
@[artikel "5" 1, artikel "5" 2, artikel "5" 3, artikel "5" 4, artikel "5" 6, artikel "13" 9]
def Risicoinventarisatie.voldoet (r : Risicoinventarisatie) : Bool :=
  r.schriftelijk && r.risicosBeschreven && r.bijzondereGroepen && r.toegangDeskundige && r.planVanAanpak && r.termijnenInPlan && r.actueel && r.inzageWerknemers &&
    r.bijstandBeschreven

/-- **Een plan zonder data is geen plan**, en een inventarisatie in een la ook niet. -/
theorem rie_termijnEnInzage (r : Risicoinventarisatie) (h : r.termijnenInPlan = false ∨ r.inzageWerknemers = false) : r.voldoet = false := by
  rcases h with h | h <;> simp [Risicoinventarisatie.voldoet, h]

/-- Art. 5 lid 5: de inlener geeft de beschrijving van de gevaren vóór het begin aan de uitlener, die haar aan de werknemer geeft. -/
@[artikel "5" 5]
def art5_lid5_voldaan (v : Werkverhouding) (begin_ : Dag) (aanUitlener : Option Dag) : Bool := v != .ingeleend || aanUitlener.any (· < begin_)

/-- **Een uitzendkracht weet waar hij aan begint voordat hij begint**: op de eerste werkdag is te laat. Voor eigen personeel geldt deze regel niet; dat kan de inventarisatie zelf
lezen. -/
theorem inlener_vooraf (d : Dag) (u : Bool) : art5_lid5_voldaan .ingeleend d (some d) = false ∧ art5_lid5_voldaan (.arbeidsovereenkomst u) d none = true := by
  simp [art5_lid5_voldaan]

/-! ## Voorlichting (art. 8) -/

/-- Wat de werkgever aan voorlichting en toezicht deed (art. 8). -/
@[artikel "8" 1, artikel "8" 2, artikel "8" 3, artikel "8" 4, artikel "8" 5]
structure Voorlichting where
  /-- Lid 1: over het werk, de risico's en de maatregelen. -/
  risicosEnMaatregelen : Bool
  /-- Lid 1: over de deskundige bijstand. -/
  bijstand : Bool
  /-- Lid 2: onderricht dat past bij de taak. -/
  onderricht : Bool
  /-- Lid 3: doel, werking en gebruik van beschermingsmiddelen en beveiligingen; `none`: die zijn er niet. -/
  beschermingUitgelegd : Option Bool := none
  /-- Lid 4: toezicht op instructies en gebruik. -/
  toezicht : Bool
  /-- Lid 5: rekening gehouden met werknemers onder de 18; `none`: die zijn er niet. -/
  jongeren : Option Bool := none
  deriving DecidableEq, Repr

@[artikel "8" 1, artikel "8" 2, artikel "8" 3, artikel "8" 4, artikel "8" 5]
def Voorlichting.voldoet (v : Voorlichting) : Bool :=
  v.risicosEnMaatregelen && v.bijstand && v.onderricht && v.beschermingUitgelegd.getD true && v.toezicht && v.jongeren.getD true

/-- **Uitleggen is niet genoeg, de werkgever moet ook kijken of het gebeurt.** -/
theorem voorlichting_toezicht (v : Voorlichting) (h : v.toezicht = false) : v.voldoet = false := by simp [Voorlichting.voldoet, h]

/-! ## Anderen en de werknemer zelf (art. 10 en 11) -/

/-- Art. 10: gevaar voor anderen dan de eigen werknemers, bij of in rechtstreeks verband met de arbeid; dan zijn doeltreffende maatregelen nodig. -/
@[artikel "10"]
def art10_voldaan (gevaarVoorAnderen doorEigenWerknemers doeltreffendeMaatregelen : Bool) : Bool := !(gevaarVoorAnderen && doorEigenWerknemers) || doeltreffendeMaatregelen

/-- **Ook de voorbijganger onder de steiger is beschermd**, tenzij een zelfstandige zonder personeel erop staat: art. 10 richt zich tot wie zijn werknemers laat werken. -/
theorem voorbijganger (v : Werkverhouding) : art10_voldaan true (art1_werknemer v) false = !art1_werknemer v := by simp [art10_voldaan]

/-- De plichten van een werknemer (art. 11). -/
@[artikel "11"]
inductive Werknemersplicht where
  /-- a -/ | juistGebruikMiddelen
  /-- b: beschermingsmiddelen gebruiken en opbergen; `vrijgesteld`: krachtens de wet is bepaald dat hij ze niet hoeft te gebruiken. -/
  | beschermingsmiddelen (vrijgesteld : Bool)
  /-- c -/ | beveiligingenIntact
  /-- d -/ | meewerkenOnderricht
  /-- e -/ | gevaarMelden
  /-- f -/ | deskundigenBijstaan
  deriving DecidableEq, Repr

/-- Art. 11: geldt de plicht? `opgeleidEnGeinstrueerd`: "overeenkomstig zijn opleiding en de door de werkgever gegeven instructies". Leeskeuze: van iemand die niets is verteld, kan bij
a–c geen juist gebruik worden gevergd; gevaar melden en meewerken moet altijd. -/
@[artikel "11"]
def Werknemersplicht.geldt (opgeleidEnGeinstrueerd : Bool) : Werknemersplicht → Bool
  | .beschermingsmiddelen vrijgesteld => opgeleidEnGeinstrueerd && !vrijgesteld
  | .juistGebruikMiddelen | .beveiligingenIntact => opgeleidEnGeinstrueerd
  | .meewerkenOnderricht | .gevaarMelden | .deskundigenBijstaan => true

/-- **De plicht van de werknemer rust op die van de werkgever.** Heeft de werkgever de beschermingsmiddelen niet uitgelegd (art. 8 lid 3), dan kan hij de werknemer het verkeerde gebruik niet
verwijten; gevaar melden moet altijd. -/
theorem werknemer_naUitleg (v : Voorlichting) (h : v.beschermingUitgelegd = some false) (x : Bool) :
    (Werknemersplicht.beschermingsmiddelen x).geldt v.voldoet = false ∧ Werknemersplicht.gevaarMelden.geldt v.voldoet = true := by
  simp [Voorlichting.voldoet, h, Werknemersplicht.geldt]

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Een beleid zonder bijzondere gevaren of belasting voldoet als de zes algemene punten in orde zijn. -/
theorem beleid_elkeEis (o a h z v g : Bool) : (Arbobeleid.mk o [] a h z [] v g).voldoet [] = true ↔ o = true ∧ a = true ∧ h = true ∧ z = true ∧ v = true ∧ g = true := by
  cases o <;> cases a <;> cases h <;> cases z <;> cases v <;> cases g <;> decide

/-- Een factor die geen stress geeft, hoeft niet in het beleid. -/
theorem beleid_zonderStress : (Arbobeleid.mk true [] true true true [] true true).voldoet [.andere false] = true ∧ (Arbobeleid.mk true [] true true true [] true true).voldoet [.andere true] = false := by decide

/-- De RI&E is er pas als alles erin staat. -/
theorem rie_elkeEis (a b c d e f g h i : Bool) : (Risicoinventarisatie.mk a b c d e f g h i).voldoet = true ↔
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true ∧ g = true ∧ h = true ∧ i = true := by simp [Risicoinventarisatie.voldoet, and_assoc]

/-- Goede voorlichting noemt risico's én bijstand, past bij de taak, en houdt rekening met beschermingsmiddelen en jongeren als die er zijn. -/
theorem voorlichting_elkeEis (r b o t : Bool) (u j : Option Bool) : (Voorlichting.mk r b o u t j).voldoet = true ↔
    r = true ∧ b = true ∧ o = true ∧ t = true ∧ u ≠ some false ∧ j ≠ some false := by
  cases r <;> cases b <;> cases o <;> cases t <;> rcases u with _ | _ | _ <;> rcases j with _ | _ | _ <;> decide

/-- Voor een gewone zieke werknemer moet de werkgever aanpassen, en een eigenrisicodrager zolang hij ziekengeld betaalt. -/
theorem aanpassen_wie (z p : Bool) : (Aanpassingsrelatie.werkgever (.arbeidsovereenkomst false)).aanpassen z = z ∧ (Aanpassingsrelatie.eigenrisicodrager p).aanpassen z = (z && p) := by
  cases z <;> cases p <;> decide

/-- Een uitzendkracht krijgt de beschrijving op tijd als de uitlener haar minstens een dag vooraf heeft. -/
theorem inlener_opTijd (d : Nat) : art5_lid5_voldaan .ingeleend (d + 1) (some d) = true ∧ art5_lid5_voldaan .ingeleend d none = false := by simp [art5_lid5_voldaan]

/-- Goed uitgelegde plichten gelden gewoon, tenzij de wet de werknemer vrijstelt van beschermingsmiddelen. -/
theorem werknemersplichten (o v : Bool) : [Werknemersplicht.juistGebruikMiddelen, .beschermingsmiddelen v, .beveiligingenIntact, .meewerkenOnderricht, .gevaarMelden, .deskundigenBijstaan].map (·.geldt o) =
    [o, o && !v, o, true, true, true] := by cases o <;> cases v <;> decide

/-- Zonder gevaar voor anderen vraagt art. 10 niets, met goede maatregelen is er ook aan voldaan. -/
theorem derden_elkeEis (g w m : Bool) : art10_voldaan g w m = false ↔ g = true ∧ w = true ∧ m = false := by cases g <;> cases w <;> cases m <;> decide

end Wetgeving.Arbeidsomstandighedenwet
