import Basis.Motivering
import Rechtspraak.HogeRaad.UitreizigstersSyrieHR2020.Maatstaf
import Wetgeving.Internationaal.EVRM.H01.Rechten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtsvorderingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnrechtmatigeDaad
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.KortGeding

/-!
# Het juridische kader: van oordelen naar gebod

De keten die de voorzieningenrechter in rov. 5.2–5.12 doorloopt, als functie van de oordelen die een rechter
moet geven. Het gerechtshof beoordeelt dezelfde vordering en vult dezelfde functie met eigen oordelen. Zo is te
zien welk oordeel het verschil maakt.
-/

namespace Rechtspraak.ConsulaireBijstandGazaRb2026

open Wetgeving Awb UitreizigstersSyrieHR2020

/-- Interpretatiekeuze: wanneer mag de rechter toetsen of de weigering redelijk is? -/
inductive Lezing where
  /-- Rov. 5.12: alleen als de Staat een bijzondere verantwoordelijkheid heeft. Zonder die verantwoordelijkheid
  is er geen "rechtsverhouding … waarbinnen een belangenafweging aan de orde is". -/
  | eerstVerantwoordelijkheid
  /-- De andere lezing: art. 3:4 Awb geldt via art. 3:1 lid 2 voor elke handeling van een bestuursorgaan, ook
  zonder bijzondere verantwoordelijkheid. Geen van de uitspraken in deze map neemt deze lezing met zoveel
  woorden aan. -/
  | altijdAfwegen
  deriving DecidableEq, Repr

/-- De oordelen waarvan de uitkomst voor één eiser afhangt. -/
structure Oordelen where
  /-- Art. 254 lid 1 Rv. -/
  spoedeisend : Bool
  /-- De eiser valt onder de rechtsmacht van de Staat. -/
  rechtsmacht : Bool
  /-- Een wet of verdrag verplicht tot consulaire bijstand, los van art. 2 en 3 EVRM. -/
  wettelijkeAanspraak : Bool
  lezing : Lezing
  /-- Bijzondere verantwoordelijkheid voor iemand zonder de Nederlandse nationaliteit. -/
  verantwoordelijk : Bool
  /-- Mensenrechten worden geschonden of dat dreigt. -/
  mensenrechten : Bool
  /-- De Staat heeft alle betrokken belangen afgewogen. -/
  afgewogen : Bool
  /-- De weigering is onevenredig: het belang van de eiser weegt zwaarder. -/
  onevenredig : Bool
  deriving DecidableEq, Repr

/-- Rov. 5.7 en 5.12: strijd met de maatschappelijke zorgvuldigheid. -/
@[overweging "5.7", overweging "5.12"]
def strijdMetZorgvuldigheid (o : Oordelen) : Bool :=
  let toetsbaar := match o.lezing with
    | .eerstVerantwoordelijkheid =>
        moetBeoordelen (bijzondereVerantwoordelijkheid false o.verantwoordelijk) o.mensenrechten
    | .altijdAfwegen => true
  toetsbaar && !inRedelijkheid { afgewogen := o.afgewogen, onevenredig := o.onevenredig }

/-- De weigering als gedraging in de zin van art. 6:162 lid 2 BW. -/
@[overweging "5.4", overweging "5.7", overweging "5.9"]
def weigering (o : Oordelen) : BurgerlijkWetboek.Gedraging where
  strijdMetWettelijkePlicht :=
    o.wettelijkeAanspraak || EVRM.schendtJegens o.rechtsmacht fun _ => o.mensenrechten
  strijdMetOngeschrevenRecht := strijdMetZorgvuldigheid o

/-- Vordering I: de rechter gebiedt de Staat zich in te spannen (art. 254 Rv, 3:296 en 6:162 BW). Het voldoende belang van art. 3:303 BW is
geen apart punt: wie een spoedeisend belang heeft, heeft ook voldoende belang. -/
@[overweging "5.1", overweging "5.3", overweging "5.18"]
def gebod (o : Oordelen) : Bool :=
  WetboekVanBurgerlijkeRechtsvordering.art254_lid1_bevoegd o.spoedeisend &&
    BurgerlijkWetboek.art3_296_lid1_veroordeling
      { verplicht := BurgerlijkWetboek.art6_162_lid2_onrechtmatig (weigering o)
        gevorderdDoorGerechtigde := true
        voldoendeBelang := o.spoedeisend }

/-- Wat een uitspraak over elk punt vaststelt; `none`: niets. -/
structure Vaststellingen where
  spoedeisend : Vaststelling := none
  rechtsmacht : Vaststelling := none
  wettelijkeAanspraak : Vaststelling := none
  lezing : Option Lezing := none
  verantwoordelijk : Vaststelling := none
  mensenrechten : Vaststelling := none
  afgewogen : Vaststelling := none
  onevenredig : Vaststelling := none

/-- Alle volledige oordelen die passen bij wat is vastgesteld. -/
def Vaststellingen.aanvullingen (v : Vaststellingen) : List Oordelen :=
  v.spoedeisend.opties.flatMap fun spoedeisend =>
  v.rechtsmacht.opties.flatMap fun rechtsmacht =>
  v.wettelijkeAanspraak.opties.flatMap fun wettelijkeAanspraak =>
  (match v.lezing with
    | some l => [l]
    | none => [.eerstVerantwoordelijkheid, .altijdAfwegen]).flatMap fun lezing =>
  v.verantwoordelijk.opties.flatMap fun verantwoordelijk =>
  v.mensenrechten.opties.flatMap fun mensenrechten =>
  v.afgewogen.opties.flatMap fun afgewogen =>
  v.onevenredig.opties.map fun onevenredig =>
    { spoedeisend, rechtsmacht, wettelijkeAanspraak, lezing, verantwoordelijk, mensenrechten,
      afgewogen, onevenredig }

/-- De oordelen passen bij de vaststellingen. -/
def Vaststellingen.strookt (v : Vaststellingen) (o : Oordelen) : Prop :=
  v.spoedeisend.strookt o.spoedeisend ∧ v.rechtsmacht.strookt o.rechtsmacht ∧
  v.wettelijkeAanspraak.strookt o.wettelijkeAanspraak ∧ (v.lezing = none ∨ v.lezing = some o.lezing) ∧
  v.verantwoordelijk.strookt o.verantwoordelijk ∧ v.mensenrechten.strookt o.mensenrechten ∧
  v.afgewogen.strookt o.afgewogen ∧ v.onevenredig.strookt o.onevenredig

/-- `aanvullingen` slaat geen mogelijkheid over: alles wat strookt, staat erin. -/
theorem Vaststellingen.volledig (v : Vaststellingen) (o : Oordelen) (h : v.strookt o) :
    o ∈ v.aanvullingen := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hl : o.lezing ∈ (match v.lezing with
      | some l => [l]
      | none => [.eerstVerantwoordelijkheid, .altijdAfwegen] : List Lezing) := by
    rcases h4 with h | h <;> rw [h]
    · cases o.lezing <;> simp
    · simp
  simp only [aanvullingen, List.mem_flatMap, List.mem_map]
  exact ⟨_, (Vaststelling.mem_opties _ _).2 h1, _, (Vaststelling.mem_opties _ _).2 h2,
    _, (Vaststelling.mem_opties _ _).2 h3, _, hl, _, (Vaststelling.mem_opties _ _).2 h5,
    _, (Vaststelling.mem_opties _ _).2 h6, _, (Vaststelling.mem_opties _ _).2 h7,
    _, (Vaststelling.mem_opties _ _).2 h8, rfl⟩

/-- Wanneer het gebod volgt als de zaak spoed heeft en de weigering onevenredig is: precies als er ook een
rechtsgrond is om de weigering te toetsen. Er zijn er vier. -/
theorem gebod_iff (o : Oordelen) (hs : o.spoedeisend = true) (ho : o.onevenredig = true) :
    gebod o = true ↔
      o.wettelijkeAanspraak = true ∨
      (o.rechtsmacht = true ∧ o.mensenrechten = true) ∨
      o.lezing = .altijdAfwegen ∨
      (o.verantwoordelijk = true ∧ o.mensenrechten = true) := by
  obtain ⟨s, r, w, l, v, m, a, n⟩ := o
  cases hs; cases ho
  cases r <;> cases w <;> cases l <;> cases v <;> cases m <;> cases a <;> decide

end Rechtspraak.ConsulaireBijstandGazaRb2026
