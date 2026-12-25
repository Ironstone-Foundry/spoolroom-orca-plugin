# Spoolroom for OrcaSlicer

Version 0.23.2. A plugin that connects OrcaSlicer 2.5 or later to your
[Spoolroom](https://spoolroom.app) account. It adds a Spoolroom tab that lists
your spools and, after every slice, says for each filament whether the spool
chosen for it has enough left. You choose the spool for each filament in
OrcaSlicer, and Spoolroom takes the grams off that spool when the print
finishes. It needs a Spoolroom account (it works on every plan).

This repository holds one published file, `spoolroom_any.py`. It is the same
file Spoolroom serves from its own site; `SHA256SUMS` lets you check it.

## Install

1. Download `spoolroom_any.py` from the latest release (or from Spoolroom:
   Settings → Printers & connections → OrcaSlicer).
2. Optional: check it with `shasum -a 256 -c SHA256SUMS` next to the download
   (on Windows, compare `Get-FileHash spoolroom_any.py` with the line in
   `SHA256SUMS`).
3. In OrcaSlicer open **Plugins**, choose **Install local plugin** and pick the
   file. **Keep the file name exactly `spoolroom_any.py`.** OrcaSlicer names the
   plugin after its file, so a browser's `spoolroom_any (1).py` installs a
   second, separate plugin: rename it first.
4. In Spoolroom make a connection code (Settings → Printers & connections →
   OrcaSlicer) and type it into the Spoolroom tab. A code is eight characters,
   works once and expires after ten minutes.

## Upgrade

Download the new `spoolroom_any.py` and install it the same way, under the
same file name. OrcaSlicer asks before it overwrites the old copy. Installing a
new version over the old one keeps this computer's connection; OrcaSlicer asks
again for the plugin's permissions. You need a new connection code only if the
connection was disconnected, revoked or expired, if you use another computer
account or OrcaSlicer data folder, or when you switch between a local install
and a Plugin Hub install. The plugin's Setup page says when a newer version is
out.

## What it asks for

- **Network:** `https://spoolroom.app` only. A redirect to any other address is
  refused, so the connection key is not sent anywhere else.
- **Threads:** network and file work run on their own threads, so OrcaSlicer's
  slicing is never held up.
- **One shared lock:** if two copies of the plugin are installed, they take
  turns through a lock the file keeps in Python's `sys.modules`, which it reads
  and writes for that alone.
- **Nothing else is declared.** OrcaSlicer asks you separately before the
  plugin may read the sliced G-code file. The plugin reads only the start and
  the end of it (the grams per filament), or `Metadata/slice_info.config` from
  a `.gcode.3mf`.
- **It writes only under OrcaSlicer's own data folder:** its state file (the
  connection and your choices) in `orca_plugins/plugin_data/spoolroom_any/`,
  which on a Mac or Linux only your account can read, and, only when you press
  "Make or update presets", a preset folder it owns. A copy installed under
  another file name uses that same folder.
- **The connection key is kept as plain JSON** in the plugin's storage folder,
  because OrcaSlicer has no secret store for plugins. That key can read your
  spools and printers and make two writes: set a printer's loaded filament
  when you save it, and keep the queued print for the file you just sliced
  with the spool you chose for each filament. It cannot change a spool or
  anything else. "Disconnect" in the plugin forgets it on this computer;
  revoke it in Spoolroom's settings to end it everywhere.

## What it sends to Spoolroom

The connection code you type; the name of your operating system (Mac,
Windows or Linux) and the plugin version, never your computer's name; and,
after a slice, each filament's grams, material and color, and the sliced
file's name, so Spoolroom can match the spools and the finished print. That
is the plan: the spool you chose for each filament. It talks to no other
service and opens no browser.

## Support

[spoolroom.app/support](https://spoolroom.app/support)

## License

See [LICENSE](LICENSE).
