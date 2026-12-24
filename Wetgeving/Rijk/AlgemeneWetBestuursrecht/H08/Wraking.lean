import Basis.Verwijzing

/-!
# Awb, afdeling 8.1.4: wraking en verschoning van rechters

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 8:15–8:20.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-- Waardoor een rechter een zaak kan verlaten. -/
@[artikel "8:15", artikel "8:19"]
inductive Rechterwissel where
  /-- Op verzoek van een partij (art. 8:15). -/
  | wraking
  /-- Op verzoek van de rechter zelf (art. 8:19). -/
  | verschoning
  deriving DecidableEq, Repr

/-- Een verzoek om wraking of verschoning (art. 8:15, 8:16 en 8:19). -/
@[artikel "8:15", artikel "8:16", artikel "8:19"]
structure Wisselverzoek where
  soort : Rechterwissel
  /-- Gedaan door een partij (wraking) of door de rechter zelf (verschoning). -/
  doorBevoegde : Bool
  /-- De rechter behandelt de zaak. -/
  rechterBehandeltZaak : Bool
  /-- Art. 8:15: door feiten of omstandigheden kan de rechterlijke onpartijdigheid schade lijden (oordeel). -/
  onpartijdigheidInGeding : Bool
  /-- Art. 8:16 lid 1, alleen bij wraking: gedaan zodra de feiten bekend werden. -/
  meteenGedaan : Bool := true
  schriftelijk : Bool
  /-- Gedaan na de aanvang van de zitting, of van het horen van partijen of getuigen in het vooronderzoek. -/
  naAanvangZittingOfHoren : Bool := false
  gemotiveerd : Bool
  /-- Art. 8:16 lid 3, alleen bij wraking: alle feiten tegelijk voorgedragen. -/
  allesTegelijk : Bool := true
  deriving DecidableEq, Repr

/-- Art. 8:16 lid 2 en 8:19 lid 2: schriftelijk, en na de aanvang van zitting of horen ook mondeling. -/
@[artikel "8:16" 2, artikel "8:19" 2]
def Wisselverzoek.vormInOrde (v : Wisselverzoek) : Bool :=
  v.gemotiveerd && (v.schriftelijk || v.naAanvangZittingOfHoren)

/-- Art. 8:16 en 8:19 lid 2: het verzoek voldoet. De eisen van lid 1 en 3 van art. 8:16 gelden alleen bij wraking. -/
@[artikel "8:16" 1, artikel "8:16" 2, artikel "8:16" 3, artikel "8:19" 1, artikel "8:19" 2]
def Wisselverzoek.inOrde (v : Wisselverzoek) : Bool :=
  v.doorBevoegde && v.rechterBehandeltZaak && v.vormInOrde &&
    (v.soort == .verschoning || (v.meteenGedaan && v.allesTegelijk))

/-- Art. 8:15 en 8:19 lid 1: het verzoek is terecht. -/
@[artikel "8:15", artikel "8:19" 1]
def Wisselverzoek.gegrond (v : Wisselverzoek) : Bool := v.inOrde && v.onpartijdigheidInGeding

/-- Art. 8:16 lid 5 en 8:19 lid 3: een verzoek op de zitting schorst het onderzoek ter zitting. -/
@[artikel "8:16" 5, artikel "8:19" 3]
def wisselverzoek_schorst (terZittingGedaan : Bool) : Bool := terZittingGedaan

/-- Een volgend wrakingsverzoek. -/
@[artikel "8:16" 4, artikel "8:18" 4]
structure VolgendVerzoek where
  zelfdeRechter : Bool
  /-- De feiten werden pas na het eerdere verzoek bekend. -/
  nieuweFeiten : Bool
  /-- Art. 8:18 lid 4: wegens misbruik is bepaald dat een volgend verzoek niet in behandeling komt. -/
  uitgeslotenWegensMisbruik : Bool := false
  deriving DecidableEq, Repr

/-- Art. 8:16 lid 4 en 8:18 lid 4: wordt het volgende verzoek in behandeling genomen? Een beslissing wegens misbruik
werkt ook als er nieuwe feiten zijn; lid 4 van art. 8:18 maakt daarvoor geen uitzondering. -/
@[artikel "8:16" 4, artikel "8:18" 4]
def VolgendVerzoek.inBehandeling (v : VolgendVerzoek) : Bool :=
  !v.uitgeslotenWegensMisbruik && (!v.zelfdeRechter || v.nieuweFeiten)

/-- De behandeling van het verzoek (art. 8:17, 8:18 en 8:20). -/
@[artikel "8:18", artikel "8:20"]
structure Wisselbehandeling where
  /-- Art. 8:17: de rechter berust in de wraking; dan is geen beslissing nodig. -/
  berust : Bool := false
  meervoudigeKamer : Bool
  /-- De betrokken rechter zit in die kamer. -/
  betrokkenRechterDoetMee : Bool
  /-- Art. 8:18 lid 1, alleen bij wraking: behandeld op een zitting. -/
  terZitting : Bool
  /-- Art. 8:18 lid 2, alleen bij wraking: verzoeker en rechter konden worden gehoord. -/
  gelegenheidGehoord : Bool
  /-- Art. 8:18 lid 3, alleen bij wraking: in het openbaar uitgesproken. -/
  openbaarUitgesproken : Bool
  gemotiveerd : Bool
  /-- Onverwijld meegedeeld aan partijen en de rechter. -/
  meegedeeld : Bool
  deriving DecidableEq, Repr

/-- Art. 8:17, 8:18 lid 1–3 en 8:20 lid 1 en 2: het verzoek is goed behandeld. Bij verschoning is geen zitting,
hoorplicht of openbare uitspraak voorgeschreven. -/
@[artikel "8:17", artikel "8:18" 1, artikel "8:18" 2, artikel "8:18" 3, artikel "8:20" 1, artikel "8:20" 2]
def Wisselbehandeling.inOrde (soort : Rechterwissel) (b : Wisselbehandeling) : Bool :=
  (soort == .wraking && b.berust) ||
    (b.meervoudigeKamer && !b.betrokkenRechterDoetMee && b.gemotiveerd && b.meegedeeld &&
      (soort == .verschoning || (b.terZitting && b.gelegenheidGehoord && b.openbaarUitgesproken)))

/-- Een rechter beslist nooit mee over zijn eigen wraking of verschoning. -/
theorem wisselbehandeling_nietEigenZaak (s : Rechterwissel) (b : Wisselbehandeling) (hb : b.berust = false)
    (h : b.betrokkenRechterDoetMee = true) : b.inOrde s = false := by simp [Wisselbehandeling.inOrde, hb, h]

/-- Art. 8:18 lid 5 en 8:20 lid 3: tegen de beslissing staat geen rechtsmiddel open. -/
@[artikel "8:18" 5, artikel "8:20" 3]
def wisselbeslissing_rechtsmiddel (_soort : Rechterwissel) : Bool := false

end Wetgeving.Awb
