import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straftoemeting
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Ontoegankelijkmaking

/-!
# Wetboek van Strafrecht, Boek 1, titel IV en V: poging, voorbereiding en deelneming (art. 45–54a)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Art. 45–46b: poging en voorbereiding -/

/-- Hoever een misdrijf is gekomen. -/
structure Pogingsfeiten where
  soort : Feitsoort := .misdrijf
  straf : Strafbedreiging
  /-- Art. 45 lid 1: het voornemen blijkt uit een begin van uitvoering. -/
  beginVanUitvoering : Bool := false
  /-- Art. 46 lid 1: opzettelijk voorwerpen, stoffen, informatiedragers, ruimten of vervoermiddelen verwerven, vervaardigen,
  invoeren, doorvoeren, uitvoeren of voorhanden hebben die tot dat misdrijf zijn bestemd. -/
  middelenVoorhanden : Bool := false
  /-- Art. 46b: het misdrijf is niet voltooid door omstandigheden die van de wil van de dader afhangen. -/
  vrijwilligTeruggetreden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 45 lid 1 en 46b: strafbare poging. Poging tot een overtreding is niet strafbaar. -/
@[artikel "45" 1, artikel "46b"]
def Pogingsfeiten.poging (p : Pogingsfeiten) : Bool :=
  p.soort == .misdrijf && p.beginVanUitvoering && !p.vrijwilligTeruggetreden

/-- Art. 46 lid 1 en 46b: strafbare voorbereiding, alleen van een misdrijf waarop acht jaar of meer staat. -/
@[artikel "46" 1, artikel "46b"]
def Pogingsfeiten.voorbereiding (p : Pogingsfeiten) : Bool :=
  p.soort == .misdrijf && p.straf.jarenOfMeer 8 && p.middelenVoorhanden && !p.vrijwilligTeruggetreden

/-- Art. 45 lid 2 en 3: de straf bij poging: twee derde van elke hoofdstraf, en twintig jaar als er levenslang op staat.
Lid 4: de bijkomende straffen blijven gelijk. -/
@[artikel "45" 2, artikel "45" 3, artikel "45" 4]
def art45_maxima (s : Strafbedreiging) : Strafmaxima := (s.maxima .misdrijf).deel 2 3 (jaar 20)

/-- Art. 46 lid 2 en 3: de straf bij voorbereiding: de helft, en vijftien jaar als er levenslang op staat. -/
@[artikel "46" 2, artikel "46" 3, artikel "46" 4]
def art46_maxima (s : Strafbedreiging) : Strafmaxima := (s.maxima .misdrijf).deel 1 2 (jaar 15)

/-- **De vaste termijnen van lid 3 sluiten aan op de breuken van lid 2.** Twintig en vijftien jaar zijn twee derde en de
helft van dertig jaar, het maximum van de tijdelijke straf bij levenslang. -/
theorem poging_levenslangSluitAan : jaar 20 = art10_lid4_maximum * 2 / 3 ∧ jaar 15 = art10_lid4_maximum / 2 := by decide

/-- Voorbereiding is nooit zwaarder bestraft dan poging. -/
theorem voorbereiding_nietZwaarder (s : Strafbedreiging) :
    (art46_maxima s).gevangenisstraf.getD 0 ≤ (art45_maxima s).gevangenisstraf.getD 0 := by
  have h : jaar 15 ≤ jaar 20 := by decide
  unfold art46_maxima art45_maxima Strafmaxima.deel
  by_cases hl : (s.maxima .misdrijf).levenslang = true
  · simpa [hl] using h
  · cases hg : (s.maxima .misdrijf).gevangenisstraf with
    | none => simp [hl]
    | some d => simp [hl]; omega

/-- Een misdrijf waarop vijftien jaar staat, zoals gijzeling (art. 282a): poging tien jaar, voorbereiding zeven en een half jaar. -/
example : (art45_maxima (gevangenisOfBoete (jaar 15) .vijfde)).gevangenisstraf = some (jaar 10) ∧
    (art46_maxima (gevangenisOfBoete (jaar 15) .vijfde)).gevangenisstraf = some (maand 90) := by decide

/-- Art. 47 lid 1 onder 2°: de middelen waarmee iemand een ander kan uitlokken. -/
@[artikel "47" 1]
inductive Uitlokkingsmiddel where
  | giften | beloften | misbruikVanGezag | geweld | bedreiging | misleiding
  | gelegenheid | middelen | inlichtingen
  deriving DecidableEq, Repr

/-- Art. 46a: mislukte uitlokking van een misdrijf. De straf is hoogstens die voor poging; is poging tot dat misdrijf niet
strafbaar, dan hoogstens die voor het misdrijf zelf. Zonder middel van art. 47 is er niets strafbaars. -/
@[artikel "46a"]
def art46a_maxima (s : Strafbedreiging) (middel : Option Uitlokkingsmiddel) (pogingStrafbaar : Bool := true) :
    Option Strafmaxima :=
  middel.map fun _ => if pogingStrafbaar then art45_maxima s else s.maxima .misdrijf

/-- **Waar poging niet strafbaar is, wordt mislukte uitlokking zwaarder bestraft.** Mishandeling is zo'n misdrijf (art. 300
lid 5): wie iemand tevergeefs tot mishandeling probeert over te halen, riskeert de volle straf. -/
theorem art46a_zwaarderZonderPoging (m : Uitlokkingsmiddel) :
    art46a_maxima (gevangenisOfBoete (jaar 3) .vierde) (some m) false =
      some ((gevangenisOfBoete (jaar 3) .vierde).maxima .misdrijf) ∧
    (art46a_maxima (gevangenisOfBoete (jaar 3) .vierde) (some m) true).map (·.gevangenisstraf) = some (some (jaar 2)) := by
  cases m <;> decide

/-! ## Art. 47–52: deelneming -/

/-- Hoe iemand bij een strafbaar feit is betrokken (art. 47 en 48). -/
@[artikel "47" 1, artikel "48"]
inductive Deelneming where
  | plegen
  | doenPlegen
  | medeplegen
  /-- Opzettelijk uitlokken met een van de middelen van art. 47. -/
  | uitlokken (middel : Uitlokkingsmiddel)
  /-- Art. 48 onder 1°: opzettelijk behulpzaam bij het plegen. -/
  | behulpzaam
  /-- Art. 48 onder 2°: opzettelijk gelegenheid, middelen of inlichtingen verschaffen. -/
  | verschaffen
  deriving DecidableEq, Repr

/-- Is dit medeplichtigheid (art. 48) in plaats van daderschap (art. 47)? -/
@[artikel "48"]
def Deelneming.medeplichtig : Deelneming → Bool
  | .behulpzaam | .verschaffen => true
  | _ => false

/-- Art. 47, 48 en 52: is deze deelneming strafbaar? Medeplichtigheid aan een overtreding niet. -/
@[artikel "47" 1, artikel "48", artikel "52"]
def Deelneming.strafbaar (d : Deelneming) (soort : Feitsoort) : Bool := !(d.medeplichtig && soort == .overtreding)

/-- Art. 47 en 49 lid 1–3: de straf voor de deelnemer. Een dader krijgt de volle straf, een medeplichtige twee derde, en
twintig jaar als er levenslang op staat. -/
@[artikel "49" 1, artikel "49" 2, artikel "49" 3]
def Deelneming.maxima (d : Deelneming) (s : Strafbedreiging) (soort : Feitsoort) : Option Strafmaxima :=
  if !d.strafbaar soort then none
  else if d.medeplichtig then some ((s.maxima soort).deel 2 3 (jaar 20)) else some (s.maxima soort)

/-- Medeplichtigheid en poging worden even zwaar bestraft. -/
theorem medeplichtig_alsPoging (s : Strafbedreiging) :
    Deelneming.behulpzaam.maxima s .misdrijf = some (art45_maxima s) := by
  simp [Deelneming.maxima, Deelneming.strafbaar, Deelneming.medeplichtig, art45_maxima]

/-- Dezelfde middelen kunnen uitlokking en medeplichtigheid opleveren: wie gelegenheid, middelen of inlichtingen verschaft
aan iemand die nog moet worden overgehaald, lokt uit; wie ze verschaft aan iemand die al wil, is medeplichtig. Het verschil
in straf is een derde. -/
theorem uitlokken_zwaarderDanVerschaffen :
    ((Deelneming.uitlokken .middelen).maxima (gevangenisOfBoete (jaar 12) .vijfde) .misdrijf).map (·.gevangenisstraf) =
      some (some (jaar 12)) ∧
    (Deelneming.verschaffen.maxima (gevangenisOfBoete (jaar 12) .vijfde) .misdrijf).map (·.gevangenisstraf) =
      some (some (jaar 8)) := by decide

/-- Art. 47 lid 2 en 49 lid 4: een uitlokker of medeplichtige staat alleen in voor de handelingen die hij opzettelijk
uitlokte of bevorderde, en voor de gevolgen daarvan. -/
@[artikel "47" 2, artikel "49" 4]
def Deelneming.aangerekend (d : Deelneming) (opzetOpHandeling gevolgVanDieHandeling : Bool) : Bool :=
  match d with
  | .uitlokken _ | .behulpzaam | .verschaffen => opzetOpHandeling || gevolgVanDieHandeling
  | _ => true

/-- Art. 50: een persoonlijke omstandigheid die straf uitsluit, vermindert of verhoogt, telt alleen voor wie zij betreft. -/
@[artikel "50"]
def art50_telt (persoonlijk betreftDezePersoon : Bool) : Bool := !persoonlijk || betreftDezePersoon

/-- Wie wordt vervolgd als een rechtspersoon het feit beging (art. 51 lid 2). -/
@[artikel "51" 2]
inductive Vervolgde where
  /-- 1° -/ | rechtspersoon
  /-- 2°: wie opdracht gaf. -/ | opdrachtgever
  /-- 2°: wie feitelijk leiding gaf aan de verboden gedraging. -/ | feitelijkLeidinggever
  | anderNatuurlijkPersoon
  deriving DecidableEq, Repr

/-- Art. 51 lid 1–3: kan deze persoon worden vervolgd voor een feit van een rechtspersoon, of van een daarmee gelijkgesteld
lichaam? Rechtspersoon, opdrachtgever en leidinggever kunnen ook samen worden vervolgd (3°). -/
@[artikel "51" 1, artikel "51" 2, artikel "51" 3]
def art51_vervolgbaar (feitVanRechtspersoon : Bool) (v : Vervolgde) : Bool :=
  feitVanRechtspersoon && v != .anderNatuurlijkPersoon

/-- Art. 51 lid 3: met een rechtspersoon gelijkgesteld. -/
@[artikel "51" 3]
inductive Gelijkgesteld where
  | vennootschapZonderRechtspersoonlijkheid
  | maatschap
  | rederij
  | doelvermogen
  deriving DecidableEq, Repr

/-- Een rechtspersoon kan niet naar de gevangenis: van de hoofdstraffen komt alleen de geldboete voor hem "in aanmerking".
Een feitelijk leidinggever kan alle straffen krijgen. -/
@[artikel "51" 2]
def Vervolgde.straffen (s : Strafbedreiging) : Vervolgde → Strafbedreiging
  | .rechtspersoon => { geldboete := s.geldboete }
  | _ => s

/-! ## Art. 53–54a: uitgever, drukker en tussenpersoon -/

/-- Een misdrijf met de drukpers, vanuit de uitgever (art. 53) of drukker (art. 54). -/
@[artikel "53", artikel "54"]
structure Drukpers where
  /-- Het stuk vermeldt naam en woonplaats van de uitgever, onderscheidenlijk de drukker. -/
  naamEnWoonplaats : Bool
  /-- Art. 53: de dader; art. 54: de persoon op wiens last is gedrukt. Bekend, of bekendgemaakt op de eerste aanmaning van
  de rechter-commissaris. -/
  opdrachtgeverBekend : Bool
  /-- Lid 2: die persoon was toen niet vervolgbaar. -/
  nietVervolgbaar : Bool := false
  /-- Lid 2: of was buiten het Rijk in Europa gevestigd. -/
  buitenEuropeesNederland : Bool := false
  deriving DecidableEq, Repr

/-- Art. 53 en 54: de uitgever of drukker wordt als zodanig niet vervolgd. -/
@[artikel "53" 1, artikel "53" 2, artikel "54" 1, artikel "54" 2]
def Drukpers.nietVervolgd (d : Drukpers) : Bool :=
  d.naamEnWoonplaats && d.opdrachtgeverBekend && !d.nietVervolgbaar && !d.buitenEuropeesNederland

/-- Art. 54a: een tussenpersoon die gegevens van een ander doorgeeft of opslaat, wordt niet vervolgd als hij voldoet aan een
bevel (art. 125p Wetboek van Strafvordering), een verwijderingsbevel tegen terroristische inhoud (art. 3 lid 1 Verordening (EU) 2021/784) of een
bevel van de Autoriteit online Terroristisch en Kinderpornografisch Materiaal (art. 6 lid 1 Wet bestuursrechtelijke aanpak online
kinderpornografisch materiaal).
Interpretatiekeuze: zonder bevel of beslissing is aan de voorwaarde niet voldaan en geldt de uitsluiting niet. De andere
lezing: een tussenpersoon die nog geen bevel kreeg, kan er ook geen schenden. Of het bevel zelf klopte, doet er niet toe: hij mag erop
vertrouwen. -/
@[artikel "54a"]
def art54a_nietVervolgd (alleenDoorgifteOfOpslag vanEenAnder : Bool) (bevel : Option WetboekVanStrafvordering.Ontoegankelijkheidsbevel)
    (verwijderingsbevel bevelKinderpornografisch opgevolgd : Bool) : Bool :=
  alleenDoorgifteOfOpslag && vanEenAnder && (bevel.isSome || verwijderingsbevel || bevelKinderpornografisch) && opgevolgd

/-- **Een bevel negeren kost de tussenpersoon zijn bescherming, van wie het ook komt.** -/
theorem art54a_nietOpgevolgd (d a : Bool) (b : Option WetboekVanStrafvordering.Ontoegankelijkheidsbevel) (v k : Bool) :
    art54a_nietVervolgd d a b v k false = false := by simp [art54a_nietVervolgd]

end Wetgeving.WetboekVanStrafrecht
